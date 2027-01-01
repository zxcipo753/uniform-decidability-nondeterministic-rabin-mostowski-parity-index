module
public import Parity.Phases

@[expose] public section
namespace Parity
open scoped Classical
open Site Parity.Part

variable {D Q A R : Type} [Fintype Q] {w : ℕ} {α β : Rank}
  {P : Place D Q → Prop} {V : Place D Q → Levels} {f : List D → Option Rank}
  {y : Place D Q} {r : Bool}

def phaseOf : Site → Option Rank
  | active b _ => some b
  | _ => none

def present (P : Place D Q → Prop) (f : List D → Option Rank) (x : Place D Q) (s : Site) :=
  P x ∧ f x.1 = phaseOf s

def regionRule {X : Type} (P : X → Prop) (zero last : X → Rank) (α : Rank) : Rule X :=
  ⟨fun x => P x ∧ zero x < α,fun y r => if r then zero y < α else last y < α,fun y _ => P y⟩

def bodyRule {X : Type} (zero first last : X → Rank) (s : Bool) (θ : Rank) : Rule X :=
  ⟨fun x => thresholdTest s θ (first x),
    fun y r => if r then zero y < θ else thresholdTest s θ (last y),fun _ r => r = false⟩

def subrule (w : ℕ) (P : Place D Q → Prop) (V : Place D Q → Levels) (α : Rank) :
    Site → Rule (Place D Q)
  | waiting => regionRule (trim w (belowAt P V α)) (fun x => (V x).zero) (fun x => (V x).base) α
  | extra => bodyRule (fun x => (V x).zero) (fun x => (V x).upper) (fun x => (V x).last) true α
  | active b primary =>
    bodyRule (fun x => (V x).zero) (fun x => (V x).base) (fun x => (V x).high) false b
  | active b secondary =>
    bodyRule (fun x => (V x).zero) (fun x => (V x).high) (fun x => (V x).upper) false b
  | active b lower =>
    regionRule (trim w (belowAt P V b)) (fun x => (V x).zero) (fun x => (V x).base) b
  | active b higher =>
    regionRule (trim w (aboveAt P V b)) (fun x => (V x).zero) (fun x => (V x).base) α

omit [Fintype Q] in
theorem present_unique (x : Place D Q) (s t : Site)
    (a : present P f x s) (b : present P f x t) (h : ticket s = ticket t) : s = t := by
  have eq := a.2.symm.trans b.2
  cases s <;> cases t <;> simp [phaseOf,ticket] at eq h ⊢
  rename_i u p b q
  cases p <;> cases q <;> simp [eq] at h ⊢

theorem first_site (p : P y) (lt : (V y).zero < α) (s : Suitable P V α w y.1 (f y.1)) :
    ∃ t, present P f y t ∧ (subrule w P V α t).start y := by
  cases h : f y.1 with
  | none =>
    rw [h] at s
    exact ⟨waiting,⟨p,h⟩,⟨⟨p,(V y).z.trans_lt lt⟩,s⟩,lt⟩
  | some b =>
    rw [h] at s
    by_cases z : b < (V y).high
    · exact ⟨active b higher,⟨p,h⟩,⟨⟨p,z⟩,s.2.2⟩,lt⟩
    · exact ⟨active b secondary,⟨p,h⟩,le_of_not_gt z⟩

theorem active_test {p : Parity.Part}
    (h : (subrule w P V α (active β p)).test y r) : arrival p α β (V y) r := by
  cases p <;> cases r <;> exact h

theorem active_stay {p : Parity.Part} (d : P y) (h : f y.1 = some β)
    (s : Suitable P V α w y.1 (some β)) (a : arrival p α β (V y) r) :
    ∃ t, Handoff α (subrule w P V α) (present P f) (active β p) y r t := by
  refine ⟨active β (continuing p β (V y) r),⟨d,h⟩,.same β p (V y) r a,?_,?_⟩
  · intro same
    have eq := (Site.active.inj same).2
    have k := continuing_test a
    rw [← eq] at k
    cases p with
    | lower => exact ⟨⟨d,k.1 rfl⟩,s.2.1⟩
    | higher => exact ⟨⟨d,k.2.1 rfl⟩,s.2.2⟩
    | primary | secondary =>
      cases r
      · rfl
      · cases eq
  · intro ne
    cases p with
    | lower => exact False.elim (ne rfl)
    | primary | secondary =>
      cases r
      · exact False.elim (ne rfl)
      · have z : (V y).zero < β := a
        exact ⟨⟨⟨d,(V y).z.trans_lt z⟩,s.2.1⟩,z⟩
    | higher =>
      simp only [continuing] at ne ⊢
      split
      · rename_i z
        rw [ite_eq_left z] at ne
        exact False.elim (ne rfl)
      · rename_i z
        exact le_of_not_gt z

theorem active_move {p : Parity.Part} (lt : β < α) (d : P y)
    (s : Suitable P V α w y.1 (f y.1)) (a : arrival p α β (V y) r)
    (c : Change (V y) (some β) (f y.1)) :
    ∃ t, Handoff α (subrule w P V α) (present P f) (active β p) y r t := by
  generalize h : f y.1 = b at s c
  cases c with
  | same => exact active_stay d h s a
  | drop _ b l k =>
    exact ⟨active b primary,⟨d,h⟩,.decrease _ _ _ l,
      fun e => False.elim (l.ne (Site.active.inj e).1.symm),fun _ => k⟩
  | stop _ z =>
    exact ⟨extra,⟨d,h⟩,.stop _ _ _ _ lt a z,fun e => (by cases e),
      fun _ => (termination_check lt a z).2⟩
  | renew _ b z k =>
    have l := z.trans_le ((V y).b.trans k)
    exact ⟨active b primary,⟨d,h⟩,.renew _ _ _ _ _ lt a z,
      fun e => False.elim (l.ne (Site.active.inj e).1),fun _ => k⟩

theorem wait_move {t : Site} (d : P y) (s : Suitable P V α w y.1 (f y.1))
    (a : (subrule w P V α t).test y r) (old : phaseOf t = none)
    (c : Change (V y) none (f y.1)) :
    ∃ u, Handoff α (subrule w P V α) (present P f) t y r u := by
  generalize h : f y.1 = b at s c
  cases c with
  | beginRegion b cover =>
    cases t with
    | active => cases old
    | waiting => exact ⟨active b primary,⟨d,h⟩,.beginWait _,fun e => (by cases e),fun _ => cover⟩
    | extra => exact ⟨active b primary,⟨d,h⟩,.beginExtra _,fun e => (by cases e),fun _ => cover⟩
  | same =>
    cases t with
    | active => cases old
    | waiting =>
      have l : (V y).base < α := by
        cases r
        · exact a
        · exact (V y).z.trans_lt a
      exact ⟨waiting,⟨d,h⟩,.wait,fun _ => ⟨⟨d,l⟩,s⟩,fun ne => False.elim (ne rfl)⟩
    | extra =>
      cases r
      · exact ⟨extra,⟨d,h⟩,.hold,fun _ => rfl,fun ne => False.elim (ne rfl)⟩
      · exact ⟨waiting,⟨d,h⟩,.resume,fun e => (by cases e),
          fun _ => ⟨⟨⟨d,(V y).z.trans_lt a⟩,s⟩,a⟩⟩

theorem install {E : Arena (Place D Q) A R}
    (ok : ∀ v, Suitable P V α w v (f v))
    (link : ∀ x a z y, E.dest x a z = some y → P y → Change (V y) (f x.1) (f y.1)) :
    Wiring E α (regionRule P (fun x => (V x).zero) (fun x => (V x).last) α)
      (subrule w P V α) (present P f) := by
  refine ⟨present_unique,fun x h => first_site h.1 h.2 (ok _),?_⟩
  intro x t a z y r l dest test
  have c := fun p => l.2 ▸ link x a z y dest p
  have o := ok x.1
  rw [l.2] at o
  cases t with
  | active b p =>
    have h := active_test test
    have arr := exit_guarantee o.1 h
    refine ⟨?_,fun d => active_move o.1 d (ok _) h (c d)⟩
    cases r
    · exact arr.1
    · exact arr.2 rfl
  | waiting =>
    refine ⟨?_,fun d => wait_move d (ok _) test rfl (c d)⟩
    cases r
    · exact ((V y).u.trans ((V y).h.trans (V y).b)).trans_lt test
    · exact test
  | extra =>
    refine ⟨?_,fun d => wait_move d (ok _) test rfl (c d)⟩
    cases r <;> exact test

end Parity
