module
public import Parity.Assembly

@[expose] public section
namespace Parity
open scoped Classical

variable {X A I : Type} {T : Term A} {V : X → I → Memory (.count T) → Prop}
  {d : Position X I (.count T) → Rank} {x : X} {k l : ℕ}

abbrev qualified (T : Term A) (V : X → I → Memory (.count T) → Prop)
    (d : Position X I (.count T) → Rank) (x : X) (k : ℕ) (P : Rank → Prop) :=
  Request T (slice (.count T) V d P) x k

theorem raise_request {P H : Rank → Prop} (h : qualified T V d x k P)
    (le : k ≤ l) (sub : ∀ a, P a → H a) : qualified T V d x l H := by
  obtain ⟨i,c,w,⟨v,t⟩,u⟩ := h
  refine ⟨i,c,w,⟨v,sub _ t⟩,?_⟩
  rcases u with ⟨f,b,q⟩|⟨f,b,q⟩
  · exact Or.inl ⟨f,b.trans_le le,q⟩
  · exact Or.inr ⟨f,b.trans le,q⟩

theorem isolate_request {P : Rank → Prop} (h : qualified T V d x k P) :
    ∃ a, P a ∧ qualified T V d x k (fun z => z = a) := by
  obtain ⟨i,c,w,⟨v,t⟩,u⟩ := h
  exact ⟨_,t,i,c,w,⟨v,rfl⟩,u⟩

theorem minimum_rank (T : Term A) (V : X → I → Memory (.count T) → Prop)
    (d : Position X I (.count T) → Rank) :
    ∃ (top : Rank) (r : X → ℕ → Rank), (∀ z, d z < top) ∧
      (∀ x, Antitone (r x)) ∧ ∀ x k s θ, θ ≤ top → (s = false → θ < top) →
        (thresholdTest s θ (r x k) ↔ qualified T V d x k (thresholdTest s θ)) := by
  let top := Order.succ (⨆ z, d z)
  have high : ∀ z, d z < top := fun z => (Ordinal.le_iSup d z).trans_lt (Order.lt_succ _)
  let C := fun x k => {a : Rank | a = top ∨ qualified T V d x k (fun z => z = a)}
  have pick := fun x k => wellFounded_lt.has_min (C x k) ⟨top,Or.inl rfl⟩
  choose r mem minimal using pick
  have best : ∀ x k a, a ∈ C x k → r x k ≤ a :=
    fun x k a h => le_of_not_gt (minimal x k a h)
  refine ⟨top,r,high,?_,?_⟩
  · intro x k l le
    apply best
    rcases mem x k with h|h
    · exact Or.inl h
    · exact Or.inr (raise_request h le (fun _ p => p))
  · intro x k s θ le strict
    constructor
    · intro p
      rcases mem x k with h|h
      · rw [h] at p
        cases s
        · exact False.elim ((strict rfl).not_ge p)
        · exact False.elim (le.not_gt p)
      · exact raise_request h le_rfl (by rintro _ rfl; exact p)
    · intro q
      obtain ⟨a,test,eq⟩ := isolate_request q
      exact lower_test (best x k a (Or.inr eq)) test

theorem zero_request {P : Rank → Prop}
    (h : Entry (.count T) (slice (.count T) V d P) x) : qualified T V d x 0 P := by
  obtain ⟨i,v⟩ := h
  exact ⟨(false,i),0,fresh T,v,Or.inr ⟨rfl,le_rfl,rfl⟩⟩

end Parity
