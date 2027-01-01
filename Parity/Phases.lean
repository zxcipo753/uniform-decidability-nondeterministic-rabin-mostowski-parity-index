module
public import Parity.Join
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace Parity
open scoped Classical

abbrev Place (D Q : Type) := List D × Q

variable {D Q : Type} [Fintype Q] {w : ℕ} {α β : Rank}
  {P : Place D Q → Prop} {V : Place D Q → Levels} {v : List D}

noncomputable def row (P : Place D Q → Prop) (v : List D) :=
  Finset.univ.filter (fun q => P (v,q))

def Thin (w : ℕ) (P : Place D Q → Prop) := ∀ v, (row P v).card ≤ w

def trim (w : ℕ) (P : Place D Q → Prop) (x : Place D Q) :=
  P x ∧ (row P x.1).card ≤ w

theorem trim_thin (w : ℕ) (P : Place D Q → Prop) : Thin w (trim w P) := by
  intro v
  by_cases h : (row P v).card ≤ w
  · unfold row at h
    simp only [trim,row,h,and_true]
  · have z : row (trim w P) v = ∅ := by
      ext q
      simp [row,trim,show ¬ (Finset.univ.filter (fun q => P (v,q))).card ≤ w from h]
    rw [z,Finset.card_empty]
    exact Nat.zero_le _

theorem row_mem {q : Q} : q ∈ row P v ↔ P (v,q) := by simp [row]

theorem full_row {F : Place D Q → Prop} (thin : Thin (w+1) P)
    (sub : ∀ x, F x → P x) (large : ¬ (row F v).card ≤ w) :
    (row P v).Nonempty ∧ ∀ q, P (v,q) → F (v,q) := by
  have small := thin v
  have eq := Finset.eq_of_subset_of_card_le (s := row F v) (t := row P v)
    (fun _ h => row_mem.mpr (sub _ (row_mem.mp h))) (by omega)
  rw [eq] at large
  refine ⟨Finset.card_pos.mp (by omega),fun q p => row_mem.mp ?_⟩
  rw [eq]
  exact row_mem.mpr p

def belowAt (P : Place D Q → Prop) (V : Place D Q → Levels) (α : Rank) (x : Place D Q) :=
  P x ∧ (V x).base < α

def aboveAt (P : Place D Q → Prop) (V : Place D Q → Levels) (β : Rank) (x : Place D Q) :=
  P x ∧ β < (V x).high

def Suitable (P : Place D Q → Prop) (V : Place D Q → Levels) (α : Rank)
    (w : ℕ) (v : List D) : Option Rank → Prop
  | none => (row (belowAt P V α) v).card ≤ w
  | some b => b < α ∧ (row (belowAt P V b) v).card ≤ w ∧ (row (aboveAt P V b) v).card ≤ w

inductive Change (l : Levels) : Option Rank → Option Rank → Prop where
  | same (s) : Change l s s
  | beginRegion (b) (cover : l.base ≤ b) : Change l none (some b)
  | drop (a b) (lt : b < a) (cover : l.base ≤ b) : Change l (some a) (some b)
  | stop (a) (high : a < l.high) : Change l (some a) none
  | renew (a b) (high : a < l.high) (cover : l.base ≤ b) : Change l (some a) (some b)

theorem choose_maximum (thin : Thin (w+1) P) (le : β ≤ α)
    (full : ¬ (row (belowAt P V β) v).card ≤ w) :
    ∃ b, b < β ∧ Suitable P V α w v (some b) ∧ ∀ q, P (v,q) → (V (v,q)).base ≤ b := by
  obtain ⟨ne,all⟩ := full_row thin (fun x h => h.1) full
  obtain ⟨q,hq,maximal⟩ := Finset.exists_max_image (row P v) (fun q => (V (v,q)).base) ne
  let b := (V (v,q)).base
  have p := row_mem.mp hq
  have lt : b < β := (all q p).2
  refine ⟨b,lt,⟨lt.trans_le le,?_,?_⟩,fun z h => maximal z (row_mem.mpr h)⟩
  · by_contra big
    exact lt_irrefl b (((full_row thin (fun x h => h.1) big).2 q p).2)
  · by_contra big
    exact (not_lt.mpr (V (v,q)).b) (((full_row thin (fun x h => h.1) big).2 q p).2)

theorem next_phase (thin : Thin (w+1) P) (V : Place D Q → Levels)
    (α : Rank) (v : List D) (old : Option Rank) (bound : ∀ b, old = some b → b < α) :
    ∃ t, Suitable P V α w v t ∧ ∀ q, P (v,q) → Change (V (v,q)) old t := by
  cases old with
  | none =>
    by_cases h : (row (belowAt P V α) v).card ≤ w
    · exact ⟨none,h,fun _ _ => .same _⟩
    obtain ⟨b,_,s,u⟩ := choose_maximum thin le_rfl h
    exact ⟨some b,s,fun q p => .beginRegion _ (u q p)⟩
  | some a =>
    have lt := bound a rfl
    by_cases y : (row (belowAt P V a) v).card ≤ w
    · by_cases z : (row (aboveAt P V a) v).card ≤ w
      · exact ⟨some a,⟨lt,y,z⟩,fun _ _ => .same _⟩
      have old := (full_row thin (fun x h => h.1) z).2
      by_cases h : (row (belowAt P V α) v).card ≤ w
      · exact ⟨none,h,fun q p => .stop _ (old q p).2⟩
      obtain ⟨b,_,s,u⟩ := choose_maximum thin le_rfl h
      exact ⟨some b,s,fun q p => .renew _ _ (old q p).2 (u q p)⟩
    obtain ⟨b,l,s,u⟩ := choose_maximum thin lt.le y
    exact ⟨some b,s,fun q p => .drop _ _ l (u q p)⟩

def Layered {A R : Type} (E : Arena (Place D Q) A R) :=
  ∀ x a z y, E.dest x a z = some y → ∃ d, y.1 = d :: x.1

theorem assign_phases {A R : Type} {E : Arena (Place D Q) A R} (layers : Layered E)
    (thin : Thin (w+1) P) (V : Place D Q → Levels) (α : Rank) :
    ∃ f : List D → Option Rank, (∀ v, Suitable P V α w v (f v)) ∧
    ∀ x a z y, E.dest x a z = some y → P y → Change (V y) (f x.1) (f y.1) := by
  let Phase := {t : Option Rank // ∀ b, t = some b → b < α}
  have get : ∀ v (s : Phase), ∃ t : Phase, Suitable P V α w v t.val ∧
      ∀ q, P (v,q) → Change (V (v,q)) s.val t.val := by
    intro v s
    obtain ⟨t,h,k⟩ := next_phase thin V α v s.val s.property
    exact ⟨⟨t,by rintro b rfl; exact h.1⟩,h,k⟩
  choose step ok using get
  let phase : List D → Phase := fun v => List.rec (motive := fun _ => Phase)
    (step [] ⟨none,by simp⟩) (fun d l s => step (d::l) s) v
  refine ⟨fun v => (phase v).val,?_,?_⟩
  · rintro (_|⟨d,l⟩)
    · exact (ok [] ⟨none,by simp⟩).1
    · exact (ok (d::l) (phase l)).1
  · rintro x a z ⟨l,q⟩ d p
    obtain ⟨c,h⟩ := layers _ _ _ _ d
    change l = _ at h
    subst l
    exact (ok (c::x.1) (phase x.1)).2 q p

end Parity
