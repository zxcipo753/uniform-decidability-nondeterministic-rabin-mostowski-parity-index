module
public import Parity.Minima
public import Parity.Width

@[expose] public section
namespace Parity
open scoped Classical

variable {D Q A R I K L : Type} {T U : Term A} {N n b k e : ℕ} {g : A → Prop}
  {E : Arena (Place D Q) A R} {S : Place D Q → Prop}

-- Destination tests change only the response predicate, so the same tree
-- layering serves all the recursive calls.
def CompressTree (D Q R : Type) (T : Term A) (N n : ℕ) (K : Type) :=
  ∀ (E : Arena (Place D Q) A R), Layered E → ∀ (S : Place D Q → Prop) (I : Type)
    (G : Table (Place D Q) R I T) (V : Place D Q → I → Memory T → Prop),
    Defends E N G S (fun _ => True) V →
    ∃ (F : Table (Place D Q) R K T) (J : Place D Q → K → Memory T → Prop),
      Defends E n F S (fun _ => True) J

theorem layered_compress_sum (a : CompressTree D Q R T N n K) (b : CompressTree D Q R U N n L) :
    CompressTree D Q R (.sum T U) N n (K × L) := by
  intro E layers S I G V h
  have l := restrict_defense (U := T) h Sum.inl (fun w => w.2.1)
    (fun w => w.1 ≠ some true) (by simp [fresh]) rfl (fun _ => rfl)
    (fun _ _ _ ok leg => ⟨⟨ok,leg⟩,(by simp [advance,Sum.elim]),rfl⟩)
  have r := restrict_defense (U := U) h Sum.inr (fun w => w.2.2)
    (fun w => w.1 ≠ some false) (by simp [fresh]) rfl (fun _ => rfl)
    (fun _ _ _ ok leg => ⟨⟨ok,leg⟩,(by simp [advance,Sum.elim]),rfl⟩)
  obtain ⟨_,_,u⟩ := a _ layers _ _ _ _ l
  obtain ⟨_,_,v⟩ := b _ layers _ _ _ _ r
  exact ⟨_,_,combine_defense u v⟩

theorem layered_compress_count {K : Type} (nN : n ≤ N) (ih : CompressTree D Q R T N n K) :
    CompressTree D Q R (.count T) N n (Bool × K) := by
  intro E layers S I G V h
  let M := threshold T V n
  have aux : ∀ k : ℕ, ∃ (F : Table (Place D Q) R K T) (J : (Place D Q) → K → Memory T → Prop),
      k ≤ n → Defends E n F (fun x => M x ≤ k) (fun y => M y ≤ k+1) J := by
    intro k
    obtain ⟨F,J,z⟩ := ih (testArena E _) layers _ _ _ _ (segment_defense h nN (min k n) (min_le_right ..))
    refine ⟨F,J,fun le => ?_⟩
    rw [min_eq_left le] at z
    exact restore_test z
  choose F J fam using aux
  have e := counted_defense (M := M) (F := F) (J := J) (E := E) (n := n) fam
  refine ⟨_,_,fun x s => e.init x ?_,e.reply,e.infinite⟩
  apply Nat.eq_zero_of_le_zero
  exact threshold_le ⟨(false,G.entry x),0,fresh T,h.init x s,Or.inr ⟨rfl,le_rfl,rfl⟩⟩

theorem layered_compress_odd (g : A → Prop) (odd : e % 2 = 1) (dominates : ∀ m, output T m ≤ e)
    (ih : CompressTree D Q R T N n K) : CompressTree D Q R (.restart g e T) N n K := by
  intro E layers S I G V h
  obtain ⟨F,J,body⟩ := ih (testArena E _) layers _ _ _ _ (loop_segment (T := T) (V := V) h)
  have answers : ∀ x a, ∃ r, Reach T V x → E.offer x a → g a →
      E.ok x a r ∧ ∀ y, E.dest x a r = some y → Entry T V y := by
    intro x a
    by_cases z : Reach T V x
    · obtain ⟨i,q,v⟩ := z
      refine ⟨(G.act x i a none).1,fun _ o t => ?_⟩
      have m := h.reply x i q a none v o t
      exact ⟨m.1,fun y d => ⟨_,(m.2 y d).2⟩⟩
    · exact ⟨(G.act x (G.entry x) a none).1,fun u => False.elim (z u)⟩
  choose r hr using answers
  have z := close_odd odd dominates (fun _ b => by obtain ⟨i,v⟩ := b; exact ⟨i,_,v⟩)
    (restore_test body) hr
  exact ⟨_,_,fun x s => z.init x ⟨_,h.init x s⟩,z.reply,z.infinite⟩

variable {W : Place D Q → I → Memory (.count T) → Prop} {G : Table (Place D Q) R I (.count T)}

theorem layered_compressed_segment {U : Place D Q → Prop} (layers : Layered E) (room : k+b ≤ N) (h : Defends E N G S U W)
    (ih : CompressTree D Q R (.count T) b n K) :
    ∃ (F : Table (Place D Q) R K (.count T)) (J : (Place D Q) → K → Memory (.count T) → Prop),
    Defends E n F (fun x => Request T W x k)
      (fun y => U y ∧ Request T W y (k+b+1)) J := by
  have o := offset_defense room h
  let test := fun y => U y ∧ Request T W y (k+b+1)
  have adapter : Defends (testArena E test) b (offsetGraph G W k)
      (fun x => Request T W x k) (fun _ => True) (OffsetInv T W b k) := by
    refine ⟨o.init,?_,o.infinite⟩
    intro x i q a m v off leg
    have z := o.reply x i q a m v off leg
    exact ⟨⟨z.1,fun y e => (z.2 y e).1⟩,fun y e => ⟨trivial,(z.2 y e).2⟩⟩
  obtain ⟨F,J,z⟩ := ih (testArena E _) layers _ _ _ _ adapter
  exact ⟨F,J,restore_test z⟩

theorem layered_even_segments
    {G : Table (Place D Q) R I (.restart g e (.count T))} {V : (Place D Q) → I → Memory (.count T) → Prop}
    (layers : Layered E) (h : Defends E N G S (fun _ => True) V) (even : e % 2 = 0)
    (dom : ∀ m, output (.count T) m ≤ e) (ih : CompressTree D Q R (.count T) b n K) :
    ∃ r : Position (Place D Q) I (.count T) → Ordinal.{0}, Ranked E G V N r ∧
    ∀ (s : Bool) (θ : Ordinal.{0}) (k : ℕ), k+b+1 ≤ N →
      let W := slice (.count T) V r (thresholdTest s θ)
      (∃ (F : Table (Place D Q) R K (.count T)) (J : (Place D Q) → K → Memory (.count T) → Prop),
        Defends E n F (fun x => Request T W x k)
          (fun y => Reach (.count T) W y ∧ Request T W y (k+b+1)) J) ∧
      ∀ x a, Reach (.count T) W x → E.offer x a → g a →
        ∃ z, E.ok x a z ∧ ∀ y, E.dest x a z = some y →
          Entry (.count T) (slice (.count T) V r (thresholdTest true θ)) y := by
  obtain ⟨r,rank⟩ := defense_height (T := .count T) even dom h
  refine ⟨r,rank,fun s θ k room => ?_⟩
  exact ⟨layered_compressed_segment layers (by omega) (ranked_segment (T := .count T) h rank s θ) ih,
    fun _ _ u v w => ranked_restart (T := .count T) h rank u v w⟩

theorem layered_simultaneous {K : Type} [Nonempty R] (layers : Layered E) (h : CompressTree D Q R T N n K) :
    UniformGraph E T N n K := by
  have each : ∀ x, ∃ (I : Type) (G : Table (Place D Q) R I T) (V : (Place D Q) → I → Memory T → Prop),
      Defends E N G (fun y => x = y ∧ WinsFrom E T N x) (fun _ => True) V := by
    intro x
    by_cases w : WinsFrom E T N x
    · obtain ⟨I,G,V,v⟩ := w
      exact ⟨I,G,V,fun y e => v.init y e.1,v.reply,v.infinite⟩
    · exact ⟨Unit,⟨fun _ => (),fun _ _ _ _ => (Classical.arbitrary R,())⟩,
        fun _ _ _ => False,fun _ s => w s.2,
        fun _ _ _ _ _ v => False.elim v,fun _ _ _ _ _ v => False.elim v⟩
  choose I G V d using each
  apply h E layers _ (Sigma I) (gather G) (fun x i q => V i.1 x i.2 q)
  constructor
  · exact fun x w => (d x).init x ⟨rfl,w⟩
  · exact fun x i q a m v o l => (d i.1).reply x i.2 q a m v o l
  · intro x i q a m init play win
    let base := (i 0).1
    let j : ℕ → I base := fun k => Nat.rec (motive := fun _ => I base) (i 0).2
      (fun l z => ((G base).act (x l) z (a l) (m l)).2) k
    have e : ∀ k, i k = ⟨base,j k⟩ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [(play k).2.2.2.1,ih]
        rfl
    apply (d base).infinite x j q a m init _ win
    intro k
    have p := play k
    rw [e k] at p
    exact ⟨p.1,p.2.1,p.2.2.1,rfl,p.2.2.2.2⟩

end Parity
