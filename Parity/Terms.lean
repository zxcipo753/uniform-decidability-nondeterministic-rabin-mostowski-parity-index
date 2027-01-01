module
public import Parity.Trees

@[expose] public section
namespace Parity

-- The ordinary letter includes the identity of the consuming instruction
-- when more than one action at that address is available.
inductive Term (A : Type) where
  | leaf (test : A → Prop) (out : ℕ)
  | sum (T U : Term A)
  | count (T : Term A)
  | restart (test : A → Prop) (out : ℕ) (T : Term A)

variable {A : Type}

def termRec {C : Term A → Type}
    (hLeaf : ∀ g e, C (.leaf g e))
    (hSum : ∀ T U, C T → C U → C (.sum T U))
    (hCount : ∀ T, C T → C (.count T))
    (hRestart : ∀ g e T, C T → C (.restart g e T)) :
    (T : Term A) → C T
  | .leaf g e => hLeaf g e
  | .sum T U => hSum T U (termRec hLeaf hSum hCount hRestart T) (termRec hLeaf hSum hCount hRestart U)
  | .count T => hCount T (termRec hLeaf hSum hCount hRestart T)
  | .restart g e T => hRestart g e T (termRec hLeaf hSum hCount hRestart T)

def Memory : Term A → Type
  | .leaf .. => Bool
  | .sum T U => Option Bool × Memory T × Memory U
  | .count T => ℕ × Memory T
  | .restart _ _ T => Memory T

def Offer : Term A → Type
  | .leaf .. => Unit
  | .sum T U => Sum (Offer T) (Offer U)
  | .count T => Bool × Offer T
  | .restart _ _ T => Option (Offer T)

def fresh : (T : Term A) → Memory T
  | .leaf .. => false
  | .sum T U => (none,fresh T,fresh U)
  | .count T => (0,fresh T)
  | .restart _ _ T => fresh T

def output : (T : Term A) → Offer T → ℕ
  | .leaf _ e, _ => e
  | .sum T U, m => Sum.elim (output T) (output U) m
  | .count T, m => output T m.2
  | .restart _ e T, m => Option.elim m e (output T)

def enabled (n : ℕ) (a : A) : (T : Term A) → Memory T → Offer T → Prop
  | .leaf g _, x, _ => x = false ∧ g a
  | .sum T U, x, m =>
    Sum.elim (fun l => x.1 ≠ some true ∧ enabled n a T x.2.1 l)
      (fun r => x.1 ≠ some false ∧ enabled n a U x.2.2 r) m
  | .count T, x, m =>
    if m.1 then x.1 < n ∧ enabled n a T (fresh T) m.2 else enabled n a T x.2 m.2
  | .restart g _ T, x, m => Option.elim m (g a) (enabled n a T x)

def advance : (T : Term A) → Memory T → Offer T → Memory T
  | .leaf .., _, _ => true
  | .sum T U, x, m =>
    Sum.elim (fun l => (some false,advance T x.2.1 l,x.2.2))
      (fun r => (some true,x.2.1,advance U x.2.2 r)) m
  | .count T, x, m =>
    if m.1 then (x.1+1,advance T (fresh T) m.2) else (x.1,advance T x.2 m.2)
  | .restart _ _ T, x, m => Option.elim m (fresh T) (advance T x)

-- 'ahead T x y' means y can simulate the used state x.
def ahead : (T : Term A) → Memory T → Memory T → Prop
  | .leaf .., x, y => (x = false → y = false)
  | .sum T U, x, y => (y.1 = none ∨ y.1 = x.1) ∧
    ahead T x.2.1 y.2.1 ∧ ahead U x.2.2 y.2.2
  | .count T, x, y => y.1 ≤ x.1 ∧ ahead T x.2 y.2
  | .restart _ _ T, x, y => ahead T x y

theorem ahead_refl (T : Term A) (x : Memory T) : ahead T x x := by
  induction T with
  | leaf => exact fun e => e
  | sum _ _ l r => exact ⟨Or.inr rfl,l _,r _⟩
  | count _ ih => exact ⟨le_rfl,ih _⟩
  | restart _ _ _ ih => exact ih _

theorem fresh_ahead (T : Term A) (x : Memory T) : ahead T x (fresh T) := by
  induction T with
  | leaf => exact fun _ => rfl
  | sum _ _ l r => exact ⟨Or.inl rfl,l _,r _⟩
  | count _ ih => exact ⟨Nat.zero_le _,ih _⟩
  | restart _ _ _ ih => exact ih _

theorem extend_witness {n : ℕ} {a : A} {T : Term A} {x y : Memory T} {m : Offer T}
    (sim : ahead T x y) (legal : enabled n a T x m) :
    enabled n a T y m ∧ ahead T (advance T x m) (advance T y m) := by
  induction T with
  | leaf g e => exact ⟨⟨sim legal.1,legal.2⟩,ahead_refl (.leaf g e) true⟩
  | sum T U l r =>
    obtain ⟨s,u,v⟩ := sim
    change Sum (Offer T) (Offer U) at m
    cases m with
    | inl i =>
      obtain ⟨g,h⟩ := l u (m := i) legal.2
      have ne : y.1 ≠ some true := by
        have : x.1 ≠ some true := legal.1
        rcases s with s|s <;> simp [s,this]
      exact ⟨⟨ne,g⟩,Or.inr rfl,h,v⟩
    | inr i =>
      obtain ⟨g,h⟩ := r v (m := i) legal.2
      have ne : y.1 ≠ some false := by
        have : x.1 ≠ some false := legal.1
        rcases s with s|s <;> simp [s,this]
      exact ⟨⟨ne,g⟩,Or.inr rfl,u,h⟩
  | count T ih =>
    change Bool × Offer T at m
    obtain ⟨b,i⟩ := m
    obtain ⟨s,u⟩ := sim
    cases b
    · obtain ⟨g,h⟩ := ih u (m := i) legal
      exact ⟨g,s,h⟩
    · have h : x.1 < n ∧ enabled n a T (fresh T) i := legal
      exact ⟨⟨s.trans_lt h.1,h.2⟩,Nat.succ_le_succ s,ahead_refl _ _⟩
  | restart g e T ih =>
    change Option (Offer T) at m
    cases m with
    | none => exact ⟨legal,ahead_refl T _⟩
    | some i => exact ih sim (m := i) legal

def replayState (T : Term A) (y : Memory T) (m : ℕ → Offer T) : ℕ → Memory T
  | 0 => y
  | i+1 => advance T (replayState T y m i) (m i)

theorem replay_infinite (T : Term A) (n : ℕ) (a : ℕ → A) (m : ℕ → Offer T)
    (x : ℕ → Memory T) (steps : ∀ i, enabled n (a i) T (x i) (m i) ∧
      x (i+1) = advance T (x i) (m i)) :
    ∀ i, ahead T (x i) (replayState T (fresh T) m i) ∧
      enabled n (a i) T (replayState T (fresh T) m i) (m i) := by
  intro i
  have sim : ahead T (x i) (replayState T (fresh T) m i) := by
    induction i with
    | zero => exact fresh_ahead ..
    | succ i ih =>
      rw [replayState,(steps i).2]
      exact (extend_witness ih (steps i).1).2
  exact ⟨sim,(extend_witness sim (steps i).1).1⟩

theorem insert_tick (T : Term A) {k n : ℕ} (lt : k < n) (a : A) (x : Memory T)
    (b : Bool) (m : Offer T) (legal : enabled n a (.count T) (k+1,fresh T) (b,m)) :
    enabled n a (.count T) (k,x) (true,m) ∧
    output (.count T) (true,m) = output (.count T) (b,m) ∧
    ahead (.count T) (advance (.count T) (k+1,fresh T) (b,m))
      (advance (.count T) (k,x) (true,m)) := by
  cases b
  · exact ⟨⟨lt,legal⟩,rfl,le_rfl,ahead_refl _ _⟩
  · have h : k+1 < n ∧ enabled n a T (fresh T) m := legal
    exact ⟨⟨lt,h.2⟩,rfl,Nat.le_succ _,ahead_refl _ _⟩

end Parity
