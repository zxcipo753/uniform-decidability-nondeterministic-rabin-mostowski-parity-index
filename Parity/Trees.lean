module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section
namespace Parity

def Often (P : ℕ → Prop) := ∀ a, ∃ i ≥ a, P i

def Peak (p : ℕ → ℕ) (h : ℕ) :=
  (∃ a, ∀ i ≥ a, p i ≤ h) ∧ Often (fun i => p i = h)

def Wins (p : ℕ → ℕ) := ∃ h, h % 2 = 0 ∧ Peak p h

theorem peak_unique {p : ℕ → ℕ} {h k : ℕ} (a : Peak p h) (b : Peak p k) : h = k := by
  obtain ⟨⟨m, u⟩, v⟩ := a
  obtain ⟨⟨l, w⟩, z⟩ := b
  obtain ⟨i, hi, e⟩ := v l
  obtain ⟨j, hj, f⟩ := z m
  have := w i hi
  have := u j hj
  omega

theorem no_often {P : ℕ → Prop} (h : ¬ Often P) : ∃ a, ∀ i ≥ a, ¬ P i := by
  unfold Often at h
  push Not at h
  exact h

theorem wins_tail {p q : ℕ → ℕ} (a : ℕ) (eq : ∀ i ≥ a, p i = q (i-a)) :
    Wins p ↔ Wins q := by
  constructor
  · rintro ⟨h, e, ⟨m, u⟩, v⟩
    refine ⟨h, e, ⟨m, fun j hj => ?_⟩, fun j => ?_⟩
    · simpa [eq (j+a) (by omega)] using u (j+a) (by omega)
    · obtain ⟨i, hi, f⟩ := v (j+a)
      exact ⟨i-a, by omega, (eq i (by omega)).symm.trans f⟩
  · rintro ⟨h, e, ⟨m, u⟩, v⟩
    refine ⟨h, e, ⟨m+a, fun j hj => ?_⟩, fun j => ?_⟩
    · rw [eq j (by omega)]
      exact u _ (by omega)
    · obtain ⟨i, hi, f⟩ := v j
      exact ⟨i+a, by omega, by simpa [eq (i+a) (by omega)] using
        (show q i = h from f)⟩

theorem wins_congr {p q : ℕ → ℕ} (a : ℕ) (eq : ∀ i ≥ a, p i = q i) :
    Wins p ↔ Wins q := by
  let r := fun i => q (i+a)
  exact (wins_tail (q := r) a (fun i hi => by simp [r,Nat.sub_add_cancel hi,eq i hi])).trans
    (wins_tail (p := q) (q := r) a (fun i hi => by simp [r,Nat.sub_add_cancel hi])).symm

variable {D S Q R : Type}

-- Store the most recent direction at the head.
def Chain (u : ℕ → List D) := ∀ n, ∃ d, u (n+1) = d :: u n

def Branch (u : ℕ → List D) := u 0 = [] ∧ Chain u

def AllWin (p : List D → ℕ) := ∀ u, Branch u → Wins (fun i => p (u i))

theorem chain_win {p : List D → ℕ} (w : AllWin p) {u : ℕ → List D} (c : Chain u) :
    Wins (fun i => p (u i)) := by
  suffices ∀ l : List D, ∀ v : ℕ → List D, v 0 = l → Chain v → Wins (fun i => p (v i)) from
    this (u 0) u rfl c
  intro l
  induction l with
  | nil => exact fun v h f => w v ⟨h, f⟩
  | cons d l ih =>
    intro v h f
    let y : ℕ → List D := fun n => match n with | 0 => l | k+1 => v k
    have a : Chain y := by
      rintro (_|n)
      · exact ⟨d, h⟩
      · exact f n
    apply (wins_tail (p := fun i => p (y i)) 1 ?_).mp (ih y rfl a)
    rintro (_|i) hi
    · omega
    · rfl

structure TreeAut (D S Q : Type) where
  start : Q
  color : Q → ℕ
  edge : Q → S → (D → Q) → Prop

def Run (A : TreeAut D S Q) (t : List D → S) (r : List D → Q) :=
  r [] = A.start ∧ ∀ v, A.edge (r v) (t v) (fun d => r (d :: v))

def Lang (A : TreeAut D S Q) (t : List D → S) :=
  ∃ r, Run A t r ∧ AllWin (A.color ∘ r)

def Uses (A : TreeAut D S Q) (b d : ℕ) := ∀ q, b ≤ A.color q ∧ A.color q ≤ d

def Feasible (L : (List D → S) → Prop) (b d : ℕ) :=
  ∃ (R : Type) (_ : Finite R) (B : TreeAut D S R), Uses B b d ∧ Lang B = L

-- A guide is fixed on local offers. Its guarantee quantifies over all input trees.
abbrev GuideFn (D S Q R : Type) := Q → R → S → (D → R) → D → Q

def Guided (g : GuideFn D S Q R) (t : List D → S) (x : List D → Q) (y : List D → R) :=
  ∀ v d, x (d :: v) = g (x v) (y v) (t v) (fun c => y (c :: v)) d

def Guide (A : TreeAut D S Q) (B : TreeAut D S R) (g : GuideFn D S Q R) :=
  ∀ t x y, Run B t y → AllWin (B.color ∘ y) → x [] = A.start → Guided g t x y →
    Run A t x ∧ AllWin (A.color ∘ x)

def Guidable (A : TreeAut D S Q) :=
  ∀ (R : Type) [Finite R] (B : TreeAut D S R), (∀ t, Lang B t → Lang A t) →
    ∃ g, Guide A B g

def follow (a : Q) (g : GuideFn D S Q R) (t : List D → S) (y : List D → R) : List D → Q
  | [] => a
  | d :: v => g (follow a g t y v) (y v) (t v) (fun c => y (c :: v)) d

theorem follow_guided (a : Q) (g : GuideFn D S Q R) (t : List D → S) (y : List D → R) :
    Guided g t (follow a g t y) y := by
  intro v d
  rfl

end Parity
