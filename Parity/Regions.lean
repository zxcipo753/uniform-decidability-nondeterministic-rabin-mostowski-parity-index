module
public import Parity.Segment
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section
namespace Parity

abbrev Rank := Ordinal.{0}

-- The offsets at one arrival, in increasing order of spent count.
structure Levels where
  zero : Rank
  base : Rank
  high : Rank
  upper : Rank
  last : Rank
  z : base ≤ zero
  b : high ≤ base
  h : upper ≤ high
  u : last ≤ upper

inductive Part where
  | primary | lower | higher | secondary

open Parity.Part

-- A local arrival guarantee. The restart flag refers to the outer loop only.
def arrival (p : Part) (α β : Rank) (x : Levels) (r : Bool) : Prop :=
  match p, r with
  | primary, false => x.high ≤ β
  | lower, false => x.base < β
  | higher, false => x.base < α
  | secondary, false => x.upper ≤ β
  | higher, true => x.zero < α
  | _, true => x.zero < β

theorem exit_guarantee {p : Part} {α β : Rank} {x : Levels} {r : Bool} (lt : β < α)
    (ok : arrival p α β x r) :
    x.last < α ∧ (r = true → x.zero < α) := by
  have z := x.z
  have b := x.b
  have h := x.h
  have u := x.u
  cases p <;> cases r <;> simp only [arrival] at ok <;> grind

theorem termination_check {p : Part} {α β : Rank} {x : Levels} {r : Bool} (lt : β < α)
    (ok : arrival p α β x r) (full : β < x.high) :
    (p = higher ∨ (p = secondary ∧ r = false)) ∧ x.upper < α := by
  have z := x.z
  have b := x.b
  have h := x.h
  cases p <;> cases r <;> simp only [arrival] at ok <;> grind

noncomputable def continuing (p : Part) (β : Rank) (x : Levels) (r : Bool) : Part :=
  match p with
  | primary => if r then lower else primary
  | lower => lower
  | higher => if β < x.high then higher else secondary
  | secondary => if r then lower else secondary

theorem continuing_test {p : Part} {α β : Rank} {x : Levels} {r : Bool}
    (ok : arrival p α β x r) :
    (continuing p β x r = lower → x.base < β) ∧
    (continuing p β x r = higher → β < x.high) ∧
    (continuing p β x r = secondary → p ≠ secondary → x.high ≤ β) ∧
    (continuing p β x r ≠ p → continuing p β x r = lower → x.zero < β) := by
  have z := x.z
  cases p <;> cases r <;> simp [arrival,continuing] at ok ⊢ <;> grind

inductive Site where
  | waiting
  | extra
  | active (β : Rank) (p : Part)

open Site

-- A step can stay in its region, start one, lower its maximum, or terminate.
-- The latter two cases distinguish their old-edge tests even at reactivation.
inductive Route (α : Rank) : Site → Site → Prop where
  | wait : Route α waiting waiting
  | hold : Route α extra extra
  | resume : Route α extra waiting
  | beginWait (β) : Route α waiting (active β primary)
  | beginExtra (β) : Route α extra (active β primary)
  | same (β p x r) (ok : arrival p α β x r) :
      Route α (active β p) (active β (continuing p β x r))
  | decrease (β γ p) (lt : γ < β) : Route α (active β p) (active γ primary)
  | stop (β p x r) (lt : β < α) (ok : arrival p α β x r) (z : β < x.high) :
      Route α (active β p) extra
  | renew (β γ p x r) (lt : β < α) (ok : arrival p α β x r) (z : β < x.high) :
      Route α (active β p) (active γ primary)

-- Once a play enters the primary or lower component, only a strictly
-- smaller regional maximum can start another region along that play.
def measureSite : Site → ℕ ×ₗ Rank ×ₗ ℕ
  | active β primary => toLex (0,toLex (β,1))
  | active β lower => toLex (0,toLex (β,0))
  | waiting => toLex (1,toLex (0,0))
  | extra => toLex (1,toLex (0,1))
  | active β higher => toLex (2,toLex (β,1))
  | active β secondary => toLex (2,toLex (β,0))

theorem route_drop {α : Rank} {s t : Site} (step : Route α s t) :
    s = t ∨ measureSite t < measureSite s := by
  have start : ∀ β γ p, γ < β →
      measureSite (active γ primary) < measureSite (active β p) := by
    intro β γ p lt
    cases p <;> simp [measureSite,Prod.Lex.lt_iff,lt]
  cases step with
  | wait | hold => exact Or.inl rfl
  | resume | beginWait | beginExtra => right; simp [measureSite,Prod.Lex.lt_iff]
  | decrease β γ p h => exact Or.inr (start β γ p h)
  | same β p x r _ =>
    by_cases h : β < x.high <;> cases p <;> cases r <;>
      simp [continuing,h,measureSite,Prod.Lex.lt_iff]
  | stop β p x r lt ok z =>
    rcases (termination_check lt ok z).1 with rfl|⟨rfl,_⟩ <;>
      right <;> simp [measureSite,Prod.Lex.lt_iff]
  | renew β γ p x r lt ok z =>
    rcases (termination_check lt ok z).1 with rfl|⟨rfl,_⟩ <;>
      right <;> simp [measureSite,Prod.Lex.lt_iff]

theorem eventual_residence {α : Rank} (s : ℕ → Site) (path : ∀ i, Route α (s i) (s (i+1))) :
    ∃ k, ∀ j ≥ k, s j = s k := by
  obtain ⟨_,⟨k,rfl⟩,minimal⟩ := wellFounded_lt.has_min (Set.range (measureSite ∘ s))
    ⟨_,0,rfl⟩
  refine ⟨k,fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    rcases route_drop (path j) with eq|lt
    · exact eq.symm.trans ih
    · rw [ih] at lt
      exact False.elim (minimal _ ⟨j+1,rfl⟩ lt)

end Parity
