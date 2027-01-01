module
public import Parity.Graphs

@[expose] public section
namespace Parity
open scoped Classical

variable {A X R I : Type} {T : Term A} {E : Arena X A R} {N n : ℕ}
  {S : X → Prop}

-- The original table may have arbitrarily many slots. A slot may for
-- instance name the entire history of a strategy.
def Compress (X R : Type) (T : Term A) (N n : ℕ) (K : Type) :=
  ∀ (E : Arena X A R) (S : X → Prop) (I : Type) (G : Table X R I T) (V : X → I → Memory T → Prop),
    Defends E N G S (fun _ => True) V →
    ∃ (F : Table X R K T) (J : X → K → Memory T → Prop), Defends E n F S (fun _ => True) J

variable {G : Table X R I (.count T)} {V : X → I → Memory (.count T) → Prop}

def Ready (T : Term A) (V : X → I → Memory (.count T) → Prop) (x : X) (k : ℕ)
    (i : Bool × I) (q : Memory T) :=
  ∃ c w, V x i.2 (c,w) ∧
    ((i.1 = true ∧ c < k ∧ q = fresh T) ∨ (i.1 = false ∧ c ≤ k ∧ q = w))

def Request (T : Term A) (V : X → I → Memory (.count T) → Prop) (x : X) (k : ℕ) :=
  ∃ i, Ready T V x k i (fresh T)

noncomputable def threshold (T : Term A) (V : X → I → Memory (.count T) → Prop) (n : ℕ)
    (x : X) := Nat.find (show ∃ k, Request T V x k ∨ k = n+1 from ⟨_,Or.inr rfl⟩)

theorem threshold_le {x : X} {k : ℕ} (req : Request T V x k) :
    threshold T V n x ≤ k := Nat.find_min' _ (Or.inl req)

theorem threshold_req {x : X} {k : ℕ} (kn : k ≤ n) (le : threshold T V n x ≤ k) :
    Request T V x k := by
  unfold threshold at le
  have spec := Nat.find_spec (show ∃ k, Request T V x k ∨ k = n+1 from ⟨_,Or.inr rfl⟩)
  rcases spec with ⟨i,c,w,v,r⟩|e
  · refine ⟨i,c,w,v,?_⟩
    rcases r with ⟨b,h,g⟩|⟨b,h,g⟩
    · exact Or.inl ⟨b,h.trans_le le,g⟩
    · exact Or.inr ⟨b,h.trans le,g⟩
  · omega

def testArena (E : Arena X A R) (U : X → Prop) : Arena X A R :=
  { E with ok := fun x a r => E.ok x a r ∧ ∀ y, E.dest x a r = some y → U y }

theorem restore_test {K : Type} {U : X → Prop} {F : Table X R K T} {J : X → K → Memory T → Prop}
    (h : Defends (testArena E U) n F S (fun _ => True) J) : Defends E n F S U J := by
  refine ⟨h.init,?_,h.infinite⟩
  intro x i q a m inv off leg
  have z := h.reply x i q a m inv off leg
  exact ⟨z.1.1,fun y e => ⟨z.1.2 y e,(z.2 y e).2⟩⟩

noncomputable def segment (G : Table X R I (.count T))
    (V : X → I → Memory (.count T) → Prop) (k : ℕ) : Table X R (Bool × I) T where
  entry x := if e : Request T V x k then e.choose else (false,G.entry x)
  act x i a m :=
    let z := G.act x i.2 a (i.1,m)
    (z.1,false,z.2)

theorem segment_defense (h : Defends E N G S (fun _ => True) V)
    (nN : n ≤ N) (k : ℕ) (kn : k ≤ n) :
    Defends (testArena E (fun y => threshold T V n y ≤ k+1)) N (segment G V k)
      (fun x => threshold T V n x ≤ k) (fun _ => True) (fun x => Ready T V x k) := by
  constructor
  · intro x e
    have req := threshold_req kn e
    simp only [segment,dite_eq_left req]
    exact req.choose_spec
  · rintro x i q a m ⟨c,w,v,cond⟩ off leg
    have step : enabled N a (.count T) (c,w) (i.1,m) ∧
        ∃ j ≤ k, advance (.count T) (c,w) (i.1,m) = (j,advance T q m) := by
      rcases cond with ⟨e,lt,rfl⟩|⟨e,le,rfl⟩
      · rw [e]
        exact ⟨⟨by change c < N; omega,leg⟩,c+1,lt,rfl⟩
      · rw [e]
        exact ⟨leg,c,le,rfl⟩
    obtain ⟨l,j,jk,eq⟩ := step
    have z := h.reply _ _ _ _ _ v off l
    have dest : ∀ y, E.dest x a ((segment G V k).act x i a m).1 = some y →
        V y (G.act x i.2 a (i.1,m)).2 (j,advance T q m) := by
      intro y e
      rw [← eq]
      exact (z.2 y e).2
    refine ⟨⟨z.1,fun y e => threshold_le ?_⟩,
      fun y e => ⟨trivial,j,advance T q m,dest y e,Or.inr ⟨rfl,jk,rfl⟩⟩⟩
    exact ⟨(true,_),j,advance T q m,dest y e,Or.inl ⟨rfl,by omega,rfl⟩⟩
  · rintro x i q a m ⟨c,w,v,cond⟩ path win
    let names := fun j => ((i j).1,m j)
    let start : Memory (.count T) := (c,w)
    let state := replayState (.count T) start names
    have bit : ∀ j, (i (j+1)).1 = false := fun j =>
      congrArg Prod.fst (path j).2.2.2.1
    have first : enabled N (a 0) (.count T) start (names 0) ∧
        (state 1).2 = q 1 := by
      have l := (path 0).2.1
      have g := (path 0).2.2.2.2
      change enabled N (a 0) (.count T) (c,w) ((i 0).1,m 0) ∧
        (advance (.count T) (c,w) ((i 0).1,m 0)).2 = q 1
      rcases cond with ⟨e,lt,r⟩|⟨e,_,r⟩
      · rw [r] at l g
        rw [e]
        exact ⟨⟨by change c < N; omega,l⟩,g.symm⟩
      · rw [e,← r]
        exact ⟨l,g.symm⟩
    have matchQ : ∀ j, (state (j+1)).2 = q (j+1) := by
      intro j
      induction j with
      | zero => exact first.2
      | succ j ih =>
        change (advance (.count T) (state (j+1)) ((i (j+1)).1,m (j+1))).2 = _
        rw [bit,(path (j+1)).2.2.2.2,← ih]
        rfl
    apply h.infinite x (fun j => (i j).2) state a names v _ win
    intro j
    refine ⟨(path j).1,?_,(path j).2.2.1,congrArg Prod.snd (path j).2.2.2.1,rfl⟩
    cases j with
    | zero => exact first.1
    | succ j =>
      unfold names
      rw [bit]
      have l := (path (j+1)).2.1
      rw [← matchQ j] at l
      exact l

theorem compress_count {K : Type} (nN : n ≤ N) (ih : Compress X R T N n K) :
    Compress X R (.count T) N n (Bool × K) := by
  intro E S I G V h
  let M := threshold T V n
  have aux : ∀ k : ℕ, ∃ (F : Table X R K T) (J : X → K → Memory T → Prop),
      k ≤ n → Defends E n F (fun x => M x ≤ k) (fun y => M y ≤ k+1) J := by
    intro k
    obtain ⟨F,J,z⟩ := ih _ _ _ _ _ (segment_defense h nN (min k n) (min_le_right ..))
    refine ⟨F,J,fun le => ?_⟩
    rw [min_eq_left le] at z
    exact restore_test z
  choose F J fam using aux
  have e := counted_defense (M := M) (F := F) (J := J) (E := E) (n := n) fam
  refine ⟨_,_,fun x s => e.init x ?_,e.reply,e.infinite⟩
  apply Nat.eq_zero_of_le_zero
  exact threshold_le ⟨(false,G.entry x),0,fresh T,h.init x s,Or.inr ⟨rfl,le_rfl,rfl⟩⟩

end Parity
