module
public import Parity.Pump
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace Parity

-- The extra argument is absent for the full monitor. A target symbol selects
-- the online subrelation used to construct runs in the completeness proof.
structure Machine where
  Q : Type
  init : Q
  box : ℕ → Set Q
  finite : ∀ n, (box n).Finite
  move : ℕ → Option ℕ → Q → ℕ → ℕ → Q → Prop
  inv : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Q → Prop

def mark (f : Bool) (t : ℕ) : Option ℕ := if f then some t else none

def Objective (f : Bool) (p t o : ℕ → ℕ) :=
  if f then Wins t → Wins o else Wins o → Wins p

def Walk (M : Machine) (n : ℕ) (f : Bool) (p t o : ℕ → ℕ) (x : ℕ → M.Q) (i : ℕ) :=
  x i ∈ M.box n ∧ M.move n (mark f (t i)) (x i) (p i) (o i) (x (i+1))

-- H and D are exclusive upper bounds. Lowering zero gives the empty interval.
structure Correct (M : Machine) (H b D : ℕ) : Prop where
  start : ∀ n, M.init ∈ M.box n
  range : ∀ {n z x p o y}, M.move n z x p o y → p < H ∧ b ≤ o ∧ o < D
  weaken : ∀ {n m z x p o y}, n ≤ m → M.move n z x p o y → M.move m none x p o y
  closed : ∀ {n z x p o y}, x ∈ M.box n → M.move n z x p o y → y ∈ M.box n
  fresh : ∀ p t i, M.inv p t i M.init
  extend : ∀ {p t s i x}, Sparse p t s → p i < H → b ≤ t i → t i < D →
    M.inv p t i x →
    (∃ o y, M.move (3*s+2) (some (t i)) x (p i) o y) ∧
    ∀ o y, M.move (3*s+2) (some (t i)) x (p i) o y → M.inv p t (i+1) y
  transfer : ∀ {n f p t o x a}, (∀ i ≥ a, Walk M n f p t o x i) → Objective f p t o

theorem steady {u : ℕ → ℕ} {a n : ℕ} (b : ∀ i ≥ a, u i ≤ n)
    (s : ∀ i ≥ a, u i ≤ u (i+1)) :
    ∃ k ≥ a, ∀ i ≥ k, u i = u (i+1) := by
  classical
  let P := fun j => ∃ i ≥ a, u i = j
  let m := Nat.findGreatest P n
  obtain ⟨k, hk, eq⟩ : P m := Nat.findGreatest_spec (b a le_rfl) ⟨a,le_rfl,rfl⟩
  have top : ∀ i ≥ k, u i = m := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact eq
    | succ i hi ih =>
      have l := s i (by omega)
      have e : u (i+1) ≤ m := Nat.le_findGreatest (b _ (by omega)) ⟨i+1,by omega,rfl⟩
      omega
  exact ⟨k,hk,fun i hi => (top i hi).trans (top _ (by omega)).symm⟩

def dead : Machine where
  Q := Unit
  init := ()
  box _ := Set.univ
  finite _ := Set.finite_univ
  move _ _ _ _ _ _ := False
  inv _ _ _ _ := True

theorem dead_correct {H b D : ℕ} (h : H = 0 ∨ D ≤ b) : Correct dead H b D where
  start _ := trivial
  range e := False.elim e
  weaken _ e := False.elim e
  closed _ e := False.elim e
  fresh _ _ _ := trivial
  extend _ _ _ _ _ := by omega
  transfer := by
    intro n f p t o x a w
    exact False.elim (w a le_rfl).2

-- An odd ceiling restarts on a target event. At two even ceilings
-- the source event is both the enabling test and the prescribed trigger.
def fire (h d p : ℕ) (z : Option ℕ) :=
  (d % 2 = 1 ∧ ∀ t, z = some t → t = d) ∨ (d % 2 = 0 ∧ p = h)

def enter (h d p : ℕ) (z : Option ℕ) :=
  ∀ t, z = some t → t ≤ d ∧ ¬ fire h d p z

def loop (M : Machine) (h d : ℕ) : Machine where
  Q := ℕ × M.Q
  init := (0,M.init)
  box n := Set.Iic n ×ˢ M.box n
  finite n := (Set.finite_Iic n).prod (M.finite n)
  move n z x p o y :=
    (p ≤ h ∧ fire h d p z ∧ o = d ∧ y = (0,M.init)) ∨
    (enter h d p z ∧
     ((y.1 = x.1 ∧ M.move n z x.2 p o y.2) ∨
      (z = none ∧ y.1 = x.1+1 ∧ y.1 ≤ n ∧ M.move n z M.init p o y.2)))
  inv p t i x := M.inv p t i x.2

def subH (h d : ℕ) := if d % 2 = 1 then h+1 else h
def subD (d : ℕ) := if d % 2 = 1 then d else d+1

theorem loop_correct {M : Machine} {h b d : ℕ} (bd : b ≤ d)
    (kind : d % 2 = 1 ∨ h % 2 = 0) (c : Correct M (subH h d) b (subD d)) :
    Correct (loop M h d) (h+1) b (d+1) := by
  have sub : subH h d ≤ h+1 ∧ subD d ≤ d+1 := by
    unfold subH subD
    split <;> omega
  have rng : ∀ {n z x p o y}, (loop M h d).move n z x p o y →
      p < h+1 ∧ b ≤ o ∧ o < d+1 := by
    rintro n z x p o y (⟨a,_,e,_⟩|⟨_,⟨_,r⟩|⟨_,_,_,r⟩⟩)
    · omega
    all_goals have := c.range r; omega
  refine ⟨fun n => ⟨Nat.zero_le n, c.start n⟩, @rng, ?_, ?_, fun _ _ _ => c.fresh _ _ _, ?_, ?_⟩
  · rintro n m z x p o y nm (⟨a,f,e,r⟩|⟨_,⟨l,g⟩|⟨_,l,b',g⟩⟩)
    · exact Or.inl ⟨a, by simp [fire]; unfold fire at f; grind, e, r⟩
    · exact Or.inr ⟨by simp [enter], Or.inl ⟨l, c.weaken nm g⟩⟩
    · exact Or.inr ⟨by simp [enter], Or.inr ⟨rfl,l,b'.trans nm,c.weaken nm g⟩⟩
  · rintro n z x p o y ⟨l,g⟩ (⟨_,_,_,e⟩|⟨_,⟨r,a⟩|⟨_,_,b',a⟩⟩)
    · subst y
      exact ⟨Nat.zero_le n, c.start n⟩
    · exact ⟨r.symm ▸ (show x.1 ≤ n from l), c.closed g a⟩
    · exact ⟨b', c.closed (c.start _) a⟩
  · intro p t s i x sp hp bt td inv
    have recstep : ¬ fire h d (p i) (some (t i)) →
        p i < subH h d ∧ t i < subD d := by
      simp only [fire,Option.some.injEq,forall_eq',subH,subD]
      split <;> omega
    constructor
    · by_cases f : fire h d (p i) (some (t i))
      · exact ⟨d, (0,M.init), Or.inl ⟨by omega, f, rfl, rfl⟩⟩
      · obtain ⟨hp',td'⟩ := recstep f
        obtain ⟨o,y,r⟩ := (c.extend sp hp' bt td' inv).1
        exact ⟨o, (x.1,y), Or.inr ⟨by simp [enter]; exact ⟨by omega, f⟩, Or.inl ⟨rfl,r⟩⟩⟩
    · rintro o y (⟨_,_,_,e⟩|⟨a,⟨_,r⟩|⟨z,_⟩⟩)
      · subst y
        exact c.fresh _ _ _
      · obtain ⟨hp',td'⟩ := recstep (a _ rfl).2
        exact (c.extend sp hp' bt td' inv).2 _ _ r
      · cases z
  · intro n f p t o x a w
    let restart := fun i => p i ≤ h ∧ fire h d (p i) (mark f (t i)) ∧
      o i = d ∧ x (i+1) = (0,M.init)
    by_cases inf : Often restart
    · have po : Peak o d := by
        refine ⟨⟨a,fun i hi => Nat.le_of_lt_succ (rng (w i hi).2).2.2⟩, fun k => ?_⟩
        obtain ⟨i,hi,g⟩ := inf k
        exact ⟨i,hi,g.2.2.1⟩
      by_cases odd : d % 2 = 1
      · cases f with
        | false =>
          rintro ⟨k,ek,pk⟩
          have := peak_unique po pk
          omega
        | true =>
          rintro ⟨k,ek,⟨l,bound⟩,often⟩
          obtain ⟨i,hi,r⟩ := inf l
          have e : t i = d := by
            rcases r.2.1 with ⟨_,g⟩|⟨e,_⟩
            · exact g _ rfl
            · omega
          have := bound i hi
          obtain ⟨j,hj,g⟩ := often a
          rcases (w j hj).2 with r'|⟨u,⟨_,g'⟩|⟨z,_⟩⟩
          · rcases r'.2.1 with ⟨_,v⟩|⟨e',_⟩
            · have := v (t j) rfl
              omega
            · omega
          · have := (u (t j) rfl).1
            omega
          · cases z
      · have pp : Peak p h := by
          refine ⟨⟨a,fun i hi => Nat.le_of_lt_succ (rng (w i hi).2).1⟩, fun k => ?_⟩
          obtain ⟨i,hi,r⟩ := inf k
          exact ⟨i,hi,(r.2.1.resolve_left (fun g => odd g.1)).2⟩
        cases f
        · exact fun _ => ⟨h, by omega, pp⟩
        · exact fun _ => ⟨d, by omega, po⟩
    · obtain ⟨k,hk⟩ := no_often inf
      have body := fun i (hi : i ≥ max a k) =>
        Or.resolve_left (w i (by omega)).2 (hk i (by omega))
      obtain ⟨m,hm,same⟩ := steady (u := fun i => (x i).1) (n := n) (a := max a k)
        (fun i hi => (w i (by omega)).1.1) (by
          intro i hi
          rcases (body i hi).2 with ⟨l,_⟩|⟨_,l,_⟩ <;> omega)
      apply c.transfer (n := n) (x := fun i => (x i).2) (a := m)
      intro i hi
      refine ⟨(w i (by omega)).1.2, ?_⟩
      rcases (body i (by omega)).2 with ⟨_,r⟩|⟨_,l,_⟩
      · exact r
      · have := same i hi
        omega

end Parity
