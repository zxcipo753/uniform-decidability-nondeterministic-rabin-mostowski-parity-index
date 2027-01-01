module
public import Parity.Offset

@[expose] public section
namespace Parity
open scoped Classical

variable {X A R I K : Type} {T : Term A} {g : A → Prop} {e N n b k : ℕ}
  {E : Arena X A R} {G : Table X R I (.restart g e T)}
  {S : X → Prop} {V : X → I → Memory T → Prop}

def Ranked (E : Arena X A R) (G : Table X R I (.restart g e T))
    (V : X → I → Memory T → Prop) (N : ℕ) (r : Position X I T → Ordinal.{0}) :=
  ∀ x y d, arc E G V N x y d → r y ≤ r x ∧ (d = true → r y < r x)

def slice (T : Term A) (V : X → I → Memory T → Prop) (r : Position X I T → Ordinal.{0})
    (P : Ordinal.{0} → Prop) (x : X) (i : I) (q : Memory T) := V x i q ∧ P (r (x,i,q))

def thresholdTest (strict : Bool) (θ a : Ordinal.{0}) := if strict then a < θ else a ≤ θ

theorem lower_test {a b θ : Ordinal.{0}} {s : Bool}
    (l : a ≤ b) (u : thresholdTest s θ b) : thresholdTest s θ a := by
  cases s
  · exact l.trans (show b ≤ θ from u)
  · exact l.trans_lt (show b < θ from u)

theorem ranked_segment {r : Position X I T → Ordinal.{0}}
    (h : Defends E N G S (fun _ => True) V) (rank : Ranked E G V N r)
    (s : Bool) (θ : Ordinal.{0}) :
    let W := slice T V r (thresholdTest s θ)
    Defends E N (cutLoop G W) (Entry T W) (Reach T W) W := by
  intro W
  constructor
  · intro x u
    simp only [cutLoop,dite_eq_left u]
    exact u.choose_spec
  · rintro x i q a m ⟨v,p⟩ off leg
    have z := h.reply x i q a (some m) v off leg
    refine ⟨z.1,fun y d => ?_⟩
    have le := (rank (x,i,q) (y,(G.act x i a (some m)).2,advance T q m) false
      ⟨v,a,some m,rfl,off,leg,d,rfl,rfl⟩).1
    have ok : W y (G.act x i a (some m)).2 (advance T q m) :=
      ⟨(z.2 _ d).2,lower_test le p⟩
    exact ⟨⟨_,_,ok⟩,ok⟩
  · intro x i q a m v path
    exact h.infinite x i q a (fun j => some (m j)) v.1 path

theorem ranked_restart {r : Position X I T → Ordinal.{0}}
    (h : Defends E N G S (fun _ => True) V) (rank : Ranked E G V N r)
    {s : Bool} {θ : Ordinal.{0}} {x : X} (ready : Reach T (slice T V r (thresholdTest s θ)) x)
    {a : A} (off : E.offer x a) (leg : g a) :
    ∃ z, E.ok x a z ∧ ∀ y, E.dest x a z = some y →
      Entry T (slice T V r (thresholdTest true θ)) y := by
  obtain ⟨i,q,v,p⟩ := ready
  have z := h.reply x i q a none v off leg
  refine ⟨_,z.1,fun y d => ⟨_,(z.2 y d).2,?_⟩⟩
  have lt := (rank (x,i,q) (y,(G.act x i a none).2,fresh T) true
    ⟨v,a,none,rfl,off,leg,d,rfl,rfl⟩).2 rfl
  cases s
  · exact lt.trans_le (show r (x,i,q) ≤ θ from p)
  · exact lt.trans (show r (x,i,q) < θ from p)

theorem even_segments
    {G : Table X R I (.restart g e (.count T))} {V : X → I → Memory (.count T) → Prop}
    (h : Defends E N G S (fun _ => True) V) (even : e % 2 = 0)
    (dom : ∀ m, output (.count T) m ≤ e) (ih : Compress X R (.count T) b n K) :
    ∃ r : Position X I (.count T) → Ordinal.{0}, Ranked E G V N r ∧
    ∀ (s : Bool) (θ : Ordinal.{0}) (k : ℕ), k+b+1 ≤ N →
      let W := slice (.count T) V r (thresholdTest s θ)
      (∃ (F : Table X R K (.count T)) (J : X → K → Memory (.count T) → Prop),
        Defends E n F (fun x => Request T W x k)
          (fun y => Reach (.count T) W y ∧ Request T W y (k+b+1)) J) ∧
      ∀ x a, Reach (.count T) W x → E.offer x a → g a →
        ∃ z, E.ok x a z ∧ ∀ y, E.dest x a z = some y →
          Entry (.count T) (slice (.count T) V r (thresholdTest true θ)) y := by
  obtain ⟨r,rank⟩ := defense_height (T := .count T) even dom h
  refine ⟨r,rank,fun s θ k room => ?_⟩
  exact ⟨compressed_segment (by omega) (ranked_segment (T := .count T) h rank s θ) ih,
    fun _ _ u v w => ranked_restart (T := .count T) h rank u v w⟩

end Parity
