module
public import Parity.Odd
public import Mathlib.SetTheory.Ordinal.Rank

@[expose] public section
namespace Parity
open scoped Classical

variable {Z : Type}

-- Exactly k ordinary edges, then one restart. The relation below is reversed
-- so that successors have smaller well-founded ranks.
def jump (E : Z → Z → Bool → Prop) : ℕ → Z → Z → Prop
  | 0, x, y => E x y true
  | k+1, x, y => ∃ z, E x z false ∧ jump E k z y

def desc (E : Z → Z → Bool → Prop) (y x : Z) := ∃ k, jump E k x y

theorem restart_wf (E : Z → Z → Bool → Prop)
    (fair : ∀ (x : ℕ → Z) (b : ℕ → Bool), (∀ i, E (x i) (x (i+1)) (b i)) →
      ¬ Often (fun i => b i = true)) : WellFounded (desc E) := by
  let B := {x : Z // ¬ Acc (desc E) x}
  have bad : ∀ x : B, ∃ k, ∃ y : B, jump E k x.val y.val := by
    intro x
    by_contra h
    apply x.property
    constructor
    rintro y ⟨k,z⟩
    by_contra hy
    exact h ⟨k,⟨y,hy⟩,z⟩
  let d := fun x => Nat.find (bad x)
  have step : ∀ x : B, ∃ (y : B) (b : Bool),
      E x.val y.val b ∧ (b = false → d y < d x) := by
    intro x
    obtain ⟨y,j⟩ := Nat.find_spec (bad x)
    change jump E (d x) _ _ at j
    cases eq : d x with
    | zero =>
      rw [eq] at j
      exact ⟨y,true,j,by simp⟩
    | succ k =>
      rw [eq,jump] at j
      obtain ⟨z,e,u⟩ := j
      have hz : ¬ Acc (desc E) z := fun a => y.property (a.inv ⟨k,u⟩)
      exact ⟨⟨z,hz⟩,false,e,fun _ => Nat.lt_succ_of_le (Nat.find_min' (bad ⟨z,hz⟩) ⟨y,u⟩)⟩
  choose f b ok using step
  constructor
  intro x
  by_contra h
  let path := fun i => Nat.rec (motive := fun _ => B) ⟨x,h⟩ (fun _ z => f z) i
  obtain ⟨k,last⟩ := no_often (fair (fun i => (path i).val) (fun i => b (path i))
    (fun i => (ok (path i)).1))
  have drop : ∀ j, d (path (k+j)) + j ≤ d (path k) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have e : b (path (k+j)) = false := Bool.eq_false_iff.mpr (last _ (by omega))
      have lt : d (path (k+j+1)) < d (path (k+j)) := (ok (path (k+j))).2 e
      rw [← Nat.add_assoc k j 1]
      omega
  have := drop (d (path k)+1)
  omega

theorem restart_height (E : Z → Z → Bool → Prop) (wf : WellFounded (desc E)) :
    ∃ r : Z → Ordinal.{0}, ∀ x y b, E x y b → r y ≤ r x ∧ (b = true → r y < r x) := by
  let : WellFounded (desc E) := wf
  refine ⟨WellFounded.rank (desc E),fun x y b h => ?_⟩
  cases b
  · refine ⟨?_,by simp⟩
    rw [WellFounded.rank_eq (desc E) y]
    apply Ordinal.iSup_le
    rintro ⟨z,k,u⟩
    apply Order.succ_le_iff.mpr
    exact WellFounded.rank_lt_of_rel (r := desc E) (a := z) (b := x)
      ⟨k+1,by rw [jump]; exact ⟨y,h,u⟩⟩
  · have lt := WellFounded.rank_lt_of_rel (r := desc E) (a := y) (b := x)
      ⟨0,h⟩
    exact ⟨lt.le,fun _ => lt⟩

variable {X A R I : Type} {g : A → Prop} {e N : ℕ} {T : Term A}
  {E : Arena X A R} {G : Table X R I (.restart g e T)}
  {S : X → Prop} {V : X → I → Memory T → Prop}

abbrev Position (X I : Type) (T : Term A) := X × I × Memory T

def arc (E : Arena X A R) (G : Table X R I (.restart g e T))
    (V : X → I → Memory T → Prop) (N : ℕ) (x y : Position X I T) (b : Bool) :=
  V x.1 x.2.1 x.2.2 ∧ ∃ (a : A) (m : Option (Offer T)), m.isNone = b ∧ E.offer x.1 a ∧
    enabled N a (.restart g e T) x.2.2 m ∧
    E.dest x.1 a (G.act x.1 x.2.1 a m).1 = some y.1 ∧
    y.2.1 = (G.act x.1 x.2.1 a m).2 ∧ y.2.2 = advance (.restart g e T) x.2.2 m

theorem defense_height (even : e % 2 = 0) (dominates : ∀ m, output T m ≤ e)
    (h : Defends E N G S (fun _ => True) V) :
    ∃ r : Position X I T → Ordinal.{0}, ∀ x y b, arc E G V N x y b →
      r y ≤ r x ∧ (b = true → r y < r x) := by
  apply restart_height
  apply restart_wf
  intro x b path often
  choose a m eq z using fun i => (path i).2
  apply h.infinite (fun j => (x j).1) (fun j => (x j).2.1) (fun j => (x j).2.2) a m
    (path 0).1 z
  refine ⟨e,even,⟨0,?_⟩,?_⟩
  · intro j _
    change output (.restart g e T) (m j) ≤ e
    cases m j with
    | none => exact le_rfl
    | some v => exact dominates v
  · intro j
    obtain ⟨k,hk,u⟩ := often j
    have no := (eq k).trans u
    refine ⟨k,hk,?_⟩
    change output (.restart g e T) (m k) = e
    cases a' : m k with
    | none => rfl
    | some v => simp [a'] at no

end Parity
