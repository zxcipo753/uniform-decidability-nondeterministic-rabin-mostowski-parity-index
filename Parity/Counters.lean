module
public import Parity.Acceptance

@[expose] public section
namespace Parity
namespace Pipeline

variable {A : Type}

def CellsOf : Term A → Type :=
  Term.rec.{2} (fun _ _ => Empty) (fun _ _ a b => Sum a b) (fun _ a => Option a) (fun _ _ _ a => a)

def States : Term A → Type :=
  Term.rec.{2} (fun _ _ => Bool) (fun _ _ a b => Option Bool × a × b) (fun _ a => a) (fun _ _ _ a => a)

def beginAt : (T : Term A) → States T :=
  termRec (C := States) (fun _ _ => false) (fun _ _ a b => (none,a,b)) (fun _ a => a)
    (fun _ _ _ a => a)

def restore : (T : Term A) → States T → (CellsOf T → ℕ) → Memory T
  | .leaf .., s, _ => s
  | .sum T U, s, z => (s.1,restore T s.2.1 (fun i => z (.inl i)),
      restore U s.2.2 (fun i => z (.inr i)))
  | .count T, s, z => (z none,restore T s (fun i => z (some i)))
  | .restart _ _ T, s, z => restore T s z

theorem blank (T : Term A) : restore T (beginAt T) 0 = fresh T := by
  induction T with
  | leaf => rfl
  | sum T U l r => exact Prod.ext rfl (Prod.ext l r)
  | count T ih => exact Prod.ext rfl ih
  | restart _ _ T ih => exact ih

inductive Op where
  | idle | inc | clear | one
  deriving DecidableEq

def effect : Op → ℕ → ℕ
  | .idle, z => z
  | .inc, z => z+1
  | .clear, _ => 0
  | .one, _ => 1

def wipe : Op → Op
  | .idle | .clear => .clear
  | .inc | .one => .one

def changeBy {C : Type} (f : C → Op) (v : C → ℕ) := fun i => effect (f i) (v i)

theorem wiped {C : Type} (f : C → Op) (z : C → ℕ) :
    changeBy (fun i => wipe (f i)) z = changeBy f 0 := by
  funext i; dsimp only [changeBy]; cases f i <;> rfl

def actions : (T : Term A) → Offer T → CellsOf T → Op :=
  termRec (C := fun T => Offer T → CellsOf T → Op)
    (fun _ _ _ _ => .idle)
    (fun _ _ a b (m : Offer _ ⊕ Offer _) => Sum.elim
      (fun u => Sum.elim (a u) (fun _ => .idle))
      (fun v => Sum.elim (fun _ => .idle) (b v)) m)
    (fun _ a (m : Bool × Offer _) =>
      if m.1 then fun z => Option.elim z Op.inc (fun i => wipe (a m.2 i))
      else fun z => Option.elim z Op.idle (a m.2))
    (fun _ _ _ a (m : Option (Offer _)) => Option.elim m (fun _ => .clear) a)

def control : (T : Term A) → States T → Offer T → States T
  | .leaf .., _, _ => true
  | .sum T U, s, m => Sum.elim
    (fun a => (some false,control T s.2.1 a,s.2.2))
    (fun b => (some true,s.2.1,control U s.2.2 b)) m
  | .count T, s, m => control T (if m.1 then beginAt T else s) m.2
  | .restart _ _ T, s, m => Option.elim m (beginAt T) (control T s)

def permits (a : A) : (T : Term A) → States T → Offer T → Prop
  | .leaf g _, s, _ => s = false ∧ g a
  | .sum T U, s, m => Sum.elim
    (fun b => s.1 ≠ some true ∧ permits a T s.2.1 b)
    (fun b => s.1 ≠ some false ∧ permits a U s.2.2 b) m
  | .count T, s, m => permits a T (if m.1 then beginAt T else s) m.2
  | .restart g _ T, s, m => Option.elim m (g a) (permits a T s)

theorem restore_next (T : Term A) (s : States T) (m : Offer T) (v : CellsOf T → ℕ) :
    advance T (restore T s v) m = restore T (control T s m) (changeBy (actions T m) v) := by
  induction T with
  | leaf => rfl
  | sum T U l r =>
    change Sum (Offer T) (Offer U) at m
    cases m with
    | inl b => exact Prod.ext rfl (Prod.ext (l _ b (fun i => v (.inl i))) rfl)
    | inr b => exact Prod.ext rfl (Prod.ext rfl (r _ b (fun i => v (.inr i))))
  | count T ih =>
    change Bool × Offer T at m
    rcases m with ⟨b,u⟩
    cases b
    · exact Prod.ext rfl (ih s u (fun i => v (some i)))
    · refine Prod.ext rfl ?_
      change advance T (fresh T) u =
        restore T (control T (beginAt T) u)
          (changeBy (fun i => wipe (actions T u i)) (fun i => v (some i)))
      rw [← blank,wiped,ih]
  | restart g e T ih =>
    change Option (Offer T) at m
    cases m with
    | some b => exact ih s b v
    | none => exact (blank T).symm

def Within {C : Type} (n : ℕ) (v : C → ℕ) := ∀ i, v i ≤ n

theorem restore_iff (a : A) (n : ℕ) (T : Term A) (s : States T) (m : Offer T)
    (v : CellsOf T → ℕ) (h : Within n v) :
    enabled n a T (restore T s v) m ↔ permits a T s m ∧ Within n (changeBy (actions T m) v) := by
  induction T with
  | leaf => exact ⟨fun x => ⟨x,h⟩,And.left⟩
  | sum T U l r =>
    change Sum (Offer T) (Offer U) at m
    change Sum (CellsOf T) (CellsOf U) → ℕ at v
    cases m with
    | inl b =>
      have e := l s.2.1 b (fun i => v (.inl i)) (fun i => h (.inl i))
      constructor
      · intro z
        obtain ⟨p,f⟩ := e.mp z.2
        exact ⟨⟨z.1,p⟩,fun i => Sum.rec f (fun j => h (.inr j)) i⟩
      · rintro ⟨t,u⟩
        exact ⟨t.1,e.mpr ⟨t.2,fun i => u (.inl i)⟩⟩
    | inr b =>
      have e := r s.2.2 b (fun i => v (.inr i)) (fun i => h (.inr i))
      constructor
      · intro z
        obtain ⟨p,f⟩ := e.mp z.2
        exact ⟨⟨z.1,p⟩,fun i => Sum.rec (fun j => h (.inl j)) f i⟩
      · rintro ⟨t,u⟩
        exact ⟨t.1,e.mpr ⟨t.2,fun i => u (.inr i)⟩⟩
  | count T ih =>
    change Bool × Offer T at m
    rcases m with ⟨b,u⟩
    cases b
    · have e := ih s u (fun i => v (some i)) (fun i => h (some i))
      constructor
      · intro z
        obtain ⟨p,f⟩ := e.mp z
        exact ⟨p,fun i => Option.rec (h none) f i⟩
      · exact fun z => e.mpr ⟨z.1,fun i => z.2 (some i)⟩
    · change (v none < n ∧ enabled n a T (fresh T) u) ↔
        permits a T (beginAt T) u ∧ Within n _
      rw [← blank,ih _ _ _ (by simp [Within])]
      have w := wiped (actions T u) (fun i => v (some i))
      rw [← w]
      constructor
      · rintro ⟨l,p,f⟩
        exact ⟨p,fun i => Option.rec l f i⟩
      · exact fun z => ⟨z.2 none,z.1,fun i => z.2 (some i)⟩
  | restart g e T ih =>
    change Option (Offer T) at m
    cases m with
    | some b => exact ih s b v h
    | none => exact ⟨fun p => ⟨p,fun _ => Nat.zero_le _⟩,And.left⟩

end Pipeline
end Parity
