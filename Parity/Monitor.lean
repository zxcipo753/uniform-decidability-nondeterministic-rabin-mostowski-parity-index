module
public import Parity.Split

@[expose] public section
namespace Parity

-- Structural fuel decreases whenever either of the exclusive ceilings drops.
def build (b : ℕ) : ℕ → ℕ → ℕ → Machine
  | 0, _, _ => dead
  | _+1, 0, _ => dead
  | _+1, _+1, 0 => dead
  | k+1, h+1, d+1 =>
    if d < b then dead else
    if d % 2 = 1 ∨ h % 2 = 0 then loop (build b k (subH h d) (subD d)) h d
    else fork (build b k h (d+1)) (build b k (h+1) d) h b d

theorem build_correct (b k H D : ℕ) (enough : H+D ≤ k) :
    Correct (build b k H D) H b D := by
  induction k generalizing H D with
  | zero =>
    rw [build]
    apply dead_correct
    omega
  | succ k ih =>
    cases H with
    | zero => rw [build]; exact dead_correct (Or.inl rfl)
    | succ h =>
      cases D with
      | zero => rw [build]; exact dead_correct (Or.inr (Nat.zero_le _))
      | succ d =>
        rw [build]
        split
        · apply dead_correct; omega
        split
        · apply loop_correct (by omega) (by assumption)
          apply ih
          unfold subH subD
          split <;> omega
        · exact fork_correct (by omega) (by omega) (by omega)
            (ih _ _ (by omega)) (ih _ _ (by omega))

def monitor (h b d : ℕ) := build b (h+1+(d+1)) (h+1) (d+1)

theorem monitor_correct (h b d : ℕ) : Correct (monitor h b d) (h+1) b (d+1) :=
  build_correct _ _ _ _ le_rfl

theorem monitor_sound {h b d n : ℕ} {p o : ℕ → ℕ} {x : ℕ → (monitor h b d).Q}
    (start : x 0 = (monitor h b d).init)
    (steps : ∀ i, (monitor h b d).move n none (x i) (p i) (o i) (x (i+1))) :
    Wins o → Wins p := by
  have c := monitor_correct h b d
  have fit : ∀ i, x i ∈ (monitor h b d).box n := by
    intro i
    induction i with
    | zero => rw [start]; exact c.start _
    | succ i ih => exact c.closed ih (steps i)
  exact c.transfer (n := n) (a := 0) (f := false) (p := p) (o := o)
    (x := x) (t := fun _ => 0) (fun i _ => ⟨fit i,steps i⟩)

variable {D S Q R : Type}

theorem through [Nonempty D] (v : List D) :
    ∃ u : ℕ → List D, Branch u ∧ ∃ i, u i = v := by
  suffices ∃ δ : ℕ → D, nodes δ v.length = v by
    obtain ⟨δ,h⟩ := this
    exact ⟨_, nodes_branch δ, v.length,h⟩
  induction v with
  | nil => exact ⟨fun _ => Classical.arbitrary D, rfl⟩
  | cons d v ih =>
    obtain ⟨δ,h⟩ := ih
    let γ := fun i => if i = v.length then d else δ i
    have e : ∀ i ≤ v.length, nodes γ i = nodes δ i := by
      intro i
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih =>
        intro l
        simp [nodes,ih (by omega),γ,show i ≠ v.length by omega]
    exact ⟨γ,by rw [List.length_cons,nodes,e _ le_rfl,h]; simp [γ]⟩

def Carries (A : TreeAut D S Q) (M : Machine) (n : ℕ) (T : List D → S) :=
  ∃ (r : List D → Q) (x : List D → M.Q) (o : List D → ℕ), Run A T r ∧
    x [] = M.init ∧
    (∀ v, ∃ y, M.move n none (x v) (A.color (r v)) (o v) y ∧ ∀ c, x (c :: v) = y) ∧
    AllWin o

theorem carries_sound {A : TreeAut D S Q} {h b d n : ℕ} {T : List D → S}
    (run : Carries A (monitor h b d) n T) : Lang A T := by
  obtain ⟨r,x,o,ra,init,s,w⟩ := run
  refine ⟨r,ra,fun u br => ?_⟩
  apply monitor_sound (n := n) (x := fun i => x (u i)) (by rw [br.1,init]) _ (w u br)
  intro i
  obtain ⟨c,hc⟩ := br.2 i
  obtain ⟨y,m,e⟩ := s (u i)
  simpa only [hc,e,Function.comp_apply] using m

theorem carries_mono {A : TreeAut D S Q} {h b d n m : ℕ} {T : List D → S} (nm : n ≤ m)
    (run : Carries A (monitor h b d) n T) : Carries A (monitor h b d) m T := by
  obtain ⟨r,x,o,ra,init,s,w⟩ := run
  refine ⟨r,x,o,ra,init,fun v => ?_,w⟩
  obtain ⟨y,z,e⟩ := s v
  exact ⟨y,(monitor_correct h b d).weaken nm z,e⟩

-- One fixed total choice function on finite-history data, shared by all branches.
open Classical in
noncomputable def chooseMove (M : Machine) (n : ℕ) (x : M.Q) (p t : ℕ) : ℕ × M.Q :=
  if a : ∃ u : ℕ × M.Q, M.move n (some t) x p u.1 u.2 then a.choose else (0,M.init)

theorem choose_legal {M : Machine} {n : ℕ} {x : M.Q} {p t : ℕ}
    (e : ∃ o y, M.move n (some t) x p o y) :
    M.move n (some t) x p (chooseMove M n x p t).1 (chooseMove M n x p t).2 := by
  obtain ⟨o,y,v⟩ := e
  have a : ∃ u : ℕ × M.Q, M.move n (some t) x p u.1 u.2 := ⟨(o,y),v⟩
  simp only [chooseMove,dite_eq_left a]
  exact a.choose_spec

noncomputable def states (M : Machine) (n : ℕ) (p t : List D → ℕ) : List D → M.Q
  | [] => M.init
  | _ :: v => (chooseMove M n (states M n p t v) (p v) (t v)).2

theorem carry_policy [Nonempty D] {A : TreeAut D S Q} {T : List D → S} {r : List D → Q}
    {h b d s : ℕ} {t : List D → ℕ} (ra : Run A T r)
    (top : ∀ v, A.color (r v) ≤ h) (target : ∀ v, b ≤ t v ∧ t v ≤ d)
    (wt : AllWin t)
    (sp : ∀ u, Branch u → Sparse (fun i => A.color (r (u i))) (fun i => t (u i)) s) :
    Carries A (monitor h b d) (3*s+2) T := by
  let M := monitor h b d
  have c : Correct M (h+1) b (d+1) := monitor_correct ..
  let n := 3*s+2
  let p := A.color ∘ r
  let x := states M n p t
  let move := fun v => chooseMove M n (x v) (p v) (t v)
  have next : ∀ v j, x (j :: v) = (move v).2 := fun _ _ => rfl
  have start : x [] = M.init := rfl
  have legal : ∀ v, M.move n (some (t v)) (x v) (p v) (move v).1 (move v).2 := by
    intro v
    obtain ⟨u,br,i,rfl⟩ := through v
    have inv : ∀ j, M.inv (p ∘ u) (t ∘ u) j (x (u j)) := by
      intro j
      induction j with
      | zero => rw [br.1,start]; exact c.fresh ..
      | succ j ih =>
        obtain ⟨k,hk⟩ := br.2 j
        rw [hk,next]
        have step := c.extend (sp u br) (Nat.lt_succ_of_le (top _))
          (target _).1 (Nat.lt_succ_of_le (target _).2) ih
        exact step.2 _ _ (choose_legal step.1)
    exact choose_legal (c.extend (sp u br) (Nat.lt_succ_of_le (top _))
      (target _).1 (Nat.lt_succ_of_le (target _).2) (inv i)).1
  refine ⟨r,x,fun v => (move v).1,ra,start,
    fun v => ⟨_, c.weaken le_rfl (legal v),next v⟩,fun u br => ?_⟩
  have path : ∀ i, M.move n (some (t (u i))) (x (u i)) (p (u i))
      (move (u i)).1 (x (u (i+1))) := by
    intro i
    obtain ⟨k,hk⟩ := br.2 i
    rw [hk,next]
    exact legal _
  have fit : ∀ i, x (u i) ∈ M.box n := by
    intro i
    induction i with
    | zero => rw [br.1,start]; exact c.start _
    | succ i ih => exact c.closed ih (path i)
  exact c.transfer (n := n) (a := 0) (f := true) (p := p ∘ u) (t := t ∘ u)
    (o := fun i => (move (u i)).1) (x := x ∘ u) (fun i _ => ⟨fit i,path i⟩) (wt u br)

theorem monitor_complete [Nonempty D] [Fintype Q] [Fintype R]
    {A : TreeAut D S Q} {B : TreeAut D S R} {g : GuideFn D S Q R}
    {h b d : ℕ} (guide : Guide A B g) (top : ∀ q, A.color q ≤ h) (target : Uses B b d)
    {T : List D → S} (inB : Lang B T) :
    Carries A (monitor h b d) (3*(Fintype.card Q * Fintype.card R)+2) T := by
  obtain ⟨y,ry,wy⟩ := inB
  let x := follow A.start g T y
  have gd : Guided g T x y := follow_guided A.start g T y
  have rx := (guide T x y ry wy rfl gd).1
  exact carry_policy rx (fun v => top _) (fun v => target (y v)) wy
    (fun _ br => simultaneous_pumping guide rx ry wy gd br)

end Parity
