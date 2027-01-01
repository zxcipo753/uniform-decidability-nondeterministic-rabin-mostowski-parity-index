module
public import Parity.Determined

@[expose] public section
namespace Parity

variable {X A D : Type} {G : Contest X A D} {x : X} {k : ℕ}

-- Grow a set of certified positions. Each strict expansion consumes
-- at least one previously unmarked position.
def expand (F : (X → Bool) → X → Bool) (p : X → Bool) (x : X) := p x || F p x

def saturate (F : (X → Bool) → X → Bool) : ℕ → (X → Bool) → X → Bool
  | 0, p => p
  | m+1, p => saturate F m (expand F p)

theorem saturate_fixed {F : (X → Bool) → X → Bool} {p : X → Bool}
    (same : expand F p = p) (m : ℕ) : saturate F m p = p := by
  induction m with
  | zero => rfl
  | succ m ih => rw [saturate,same,ih]

def marked [Fintype X] (p : X → Bool) := Finset.univ.filter (fun x => p x = true)

theorem saturate_closed [Fintype X] (F : (X → Bool) → X → Bool)
    (m : ℕ) (p : X → Bool) (room : Fintype.card X ≤ (marked p).card + m) :
    ∀ x, F (saturate F m p) x = true → saturate F m p x = true := by
  induction m generalizing p with
  | zero =>
    have eq := Finset.eq_of_subset_of_card_le (Finset.subset_univ (marked p))
      (by rw [Finset.card_univ]; omega)
    intro x _
    have : x ∈ marked p := by rw [eq]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp this).2
  | succ m ih =>
    by_cases same : expand F p = p
    · rw [saturate_fixed same]
      intro x h
      have z := congrFun same x
      simpa [expand,h] using z.symm
    have lt : (marked p).card < (marked (expand F p)).card := by
      apply Finset.card_lt_card
      refine ⟨?_,?_⟩
      · intro x h
        simp [marked,expand,(Finset.mem_filter.mp h).2]
      · intro sub
        apply same
        funext x
        apply Bool.eq_iff_iff.mpr
        exact ⟨fun h => (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,h⟩))).2,fun h => by simp [expand,h]⟩
    exact ih _ (by omega)

theorem saturate_sound {F : (X → Bool) → X → Bool} {W : X → Prop}
    (rule : ∀ p, (∀ x, p x = true → W x) → ∀ x, F p x = true → W x)
    (m : ℕ) (p : X → Bool) (init : ∀ x, p x = true → W x) :
    ∀ x, saturate F m p x = true → W x := by
  induction m generalizing p with
  | zero => exact init
  | succ m ih =>
    apply ih (expand F p)
    intro x e
    exact (Bool.or_eq_true_iff.mp e).elim (init x) (rule p init x)

-- Legal offers are supplied by executable Boolean data. The proof below
-- checks that data against the game's proposition-valued specification.
structure Menu (G : Contest X A D) where
  actions : List A
  replies : List D
  enabled : X → A → Bool
  actions_all : ∀ a, a ∈ actions
  replies_all : ∀ d, d ∈ replies
  spec : ∀ x a, enabled x a = true ↔ G.legal x a

def subMenu (M : Menu G) (k : ℕ) (b : Bool) (p : X → Bool) :
    Menu (ceilingGame G k b (fun x => p x = true)) :=
  ⟨M.actions,M.replies,M.enabled,M.actions_all,M.replies_all,M.spec⟩

def finalRound (M : Menu G) (x : X) :=
  M.actions.any fun a => M.enabled x a && M.replies.all fun d => G.result x a d == some true

theorem final_spec (M : Menu G) (x : X) : finalRound M x = true ↔
    ∃ a, G.legal x a ∧ ∀ d, G.result x a d = some true := by
  simp [finalRound,M.actions_all,M.replies_all,M.spec]

theorem final_correct (limit : GameCeiling G 0) (M : Menu G) (x : X) :
    CanForce G (finalRound M x) x := by
  cases e : finalRound M x with
  | true => exact terminal_policy ((final_spec M x).mp e)
  | false =>
    apply terminal_policy
    intro a l
    have z : ¬ ∀ d, G.result x a d = some true :=
      fun u => Bool.noConfusion (e.symm.trans ((final_spec M x).mpr ⟨a,l,u⟩))
    obtain ⟨d,m⟩ := not_forall.mp z
    refine ⟨d,?_⟩
    cases h : G.result x a d with
    | none => exact False.elim (Nat.not_lt_zero _ (limit _ _ _ h))
    | some r =>
      cases r
      · exact h
      · exact False.elim (m h)

def solveParity [Fintype X] : ℕ → (G : Contest X A D) → Menu G → X → Bool
  | 0, _, M => finalRound M
  | k+1, _, M =>
    let b := decide (k % 2 = 0)
    let F := fun p x => solveParity k _ (subMenu M k b p) x == (!b)
    let bad := saturate F (Fintype.card X) (fun _ => false)
    fun x => if bad x then !b else b

theorem solve_correct [Fintype X] (limit : GameCeiling G k) (M : Menu G) (x : X) :
    CanForce G (solveParity k G M x) x := by
  induction k generalizing G x with
  | zero => exact final_correct limit M x
  | succ k ih =>
    let b := decide (k % 2 = 0)
    let F := fun p y => solveParity k _ (subMenu M k b p) y == (!b)
    let bad := saturate F (Fintype.card X) (fun _ => false)
    have next : ∀ p : X → Bool, ∀ y,
        CanForce (ceilingGame G k b (fun z => p z = true))
          (solveParity k _ (subMenu M k b p) y) y := by
      intro p y
      apply ih _ (subMenu M k b p)
      intro u a d h
      obtain ⟨live,ne⟩ := cut_live h
      have := limit _ _ _ live
      change G.color a < k
      omega
    change CanForce G (if bad x then !b else b) x
    split
    · rename_i yes
      refine saturate_sound (F := F) (W := CanForce G (!b)) ?_ (Fintype.card X)
        (fun _ => false) (by simp) x yes
      intro p sub y test
      have z := next p y
      rw [show solveParity k _ (subMenu M k b p) y = (!b) from eq_of_beq test] at z
      exact escape_cut (P := fun v => p v = true) sub z
    · rename_i no
      apply resume_cut (P := fun v => bad v = true) limit (by simp [b]) _ no
      intro y ny
      have ne : solveParity k _ (subMenu M k b bad) y ≠ (!b) := by
        intro z
        apply ny
        apply saturate_closed F (Fintype.card X) (fun _ => false) (by omega) y
        exact beq_iff_eq.mpr z
      have eq : solveParity k _ (subMenu M k b bad) y = b :=
        (show ∀ u v : Bool, u ≠ (!v) → u = v by decide) _ _ ne
      have z := next bad y
      rw [eq] at z
      exact z

theorem exclusive (yes : CanForce G true x) (no : CanForce G false x) : False := by
  obtain ⟨Y,i,hi⟩ := yes
  obtain ⟨N,j,hj⟩ := no
  let Pair := {p : Y.Z × N.Z // Y.atPos p.1 = N.atPos p.2}
  have step : ∀ p : Pair, ∃ (q : Pair) (a : A) (d : D),
      Y.edge p.val.1 a d q.val.1 ∧ N.edge p.val.2 a d q.val.2 := by
    rintro ⟨⟨u,v⟩,h⟩
    change Y.atPos u = N.atPos v at h
    obtain ⟨a,l,g⟩ := Y.act u
    rw [h] at l
    obtain ⟨d,t⟩ := N.act v a l
    have z := g d
    unfold Progress at z t
    rw [h] at z
    rcases z with done|⟨r,y,ye,yq⟩
    · rw [done] at t
      simp at t
    · obtain ⟨s,n,ne,nq⟩ := t.resolve_left (by simp [r])
      exact ⟨⟨(y,n),yq.trans nq.symm⟩,a,d,ye,ne⟩
  choose f a d e using step
  let p := fun m => Nat.rec (motive := fun _ => Pair) ⟨(i,j),hi.trans hj.symm⟩
    (fun _ t => f t) m
  have win := (Y.forever (fun m => (p m).val.1) (a ∘ p) (d ∘ p) (fun m => (e (p m)).1)).mpr rfl
  exact Bool.noConfusion ((N.forever (fun m => (p m).val.2) (a ∘ p) (d ∘ p)
    (fun m => (e (p m)).2)).mp win)

theorem solve_iff [Fintype X] (limit : GameCeiling G k) (M : Menu G) (x : X) :
    solveParity k G M x = true ↔ CanForce G true x := by
  have h := solve_correct limit M x
  cases e : solveParity k G M x <;> rw [e] at h
  · exact ⟨fun u => (by cases u),fun z => False.elim (exclusive z h)⟩
  · exact ⟨fun _ => h,fun _ => rfl⟩

end Parity
