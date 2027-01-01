module
public import Parity.Odd
public import Parity.Sums

@[expose] public section
namespace Parity
open scoped Classical

variable {A X R : Type} {T : Term A} {E : Arena X A R} {N n : ℕ}

def WinsFrom (E : Arena X A R) (T : Term A) (N : ℕ) (x : X) :=
  ∃ (I : Type) (G : Table X R I T) (V : X → I → Memory T → Prop),
    Defends E N G (fun y => x = y) (fun _ => True) V

def UniformGraph (E : Arena X A R) (T : Term A) (N n : ℕ) (K : Type) :=
  ∃ (G : Table X R K T) (V : X → K → Memory T → Prop),
    Defends E n G (WinsFrom E T N) (fun _ => True) V

def gather {I : X → Type} (G : ∀ x, Table X R (I x) T) : Table X R (Sigma I) T where
  entry x := ⟨x,(G x).entry x⟩
  act x i a m := (((G i.1).act x i.2 a m).1,⟨i.1,((G i.1).act x i.2 a m).2⟩)

theorem simultaneous {K : Type} [Nonempty R] (h : Compress X R T N n K) :
    UniformGraph E T N n K := by
  have each : ∀ x, ∃ (I : Type) (G : Table X R I T) (V : X → I → Memory T → Prop),
      Defends E N G (fun y => x = y ∧ WinsFrom E T N x) (fun _ => True) V := by
    intro x
    by_cases w : WinsFrom E T N x
    · obtain ⟨I,G,V,v⟩ := w
      exact ⟨I,G,V,fun y e => v.init y e.1,v.reply,v.infinite⟩
    · exact ⟨Unit,⟨fun _ => (),fun _ _ _ _ => (Classical.arbitrary R,())⟩,
        fun _ _ _ => False,fun _ s => w s.2,
        fun _ _ _ _ _ v => False.elim v,fun _ _ _ _ _ v => False.elim v⟩
  choose I G V d using each
  apply h E _ (Sigma I) (gather G) (fun x i q => V i.1 x i.2 q)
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

def OddOnly : Term A → Prop
  | .leaf .. => True
  | .sum T U => OddOnly T ∧ OddOnly U
  | .count T => OddOnly T
  | .restart _ e T => OddOnly T ∧ e % 2 = 1 ∧ ∀ m, output T m ≤ e

def Copies : Term A → Type
  | .leaf .. => Unit
  | .sum T U => Copies T × Copies U
  | .count T => Bool × Copies T
  | .restart _ _ T => Copies T

def slots : Term A → ℕ
  | .leaf .. => 1
  | .sum T U => slots T * slots U
  | .count T => 2 * slots T
  | .restart _ _ T => slots T

theorem copies_count (T : Term A) : ∃ f : Fintype (Copies T), @Fintype.card _ f = slots T := by
  induction T with
  | leaf => exact ⟨inferInstanceAs (Fintype Unit),rfl⟩
  | sum T U l r =>
    obtain ⟨f,h⟩ := l
    obtain ⟨g,k⟩ := r
    rw [Copies,slots]
    exact ⟨inferInstance,by rw [Fintype.card_prod,h,k]⟩
  | count T ih =>
    obtain ⟨f,h⟩ := ih
    rw [Copies,slots]
    exact ⟨inferInstance,by rw [Fintype.card_prod,h,Fintype.card_bool]⟩
  | restart _ _ _ ih => exact ih

theorem odd_only_compress (t : OddOnly T) (le : n ≤ N) : Compress X R T N n (Copies T) := by
  induction T with
  | leaf => exact compress_leaf _ _
  | sum _ _ l r => exact compress_sum (l t.1) (r t.2)
  | count _ ih => exact compress_count le (ih t)
  | restart g _ _ ih => exact compress_odd g t.2.1 t.2.2 (ih t.1)

theorem odd_only_width [Nonempty R] (t : OddOnly T) (le : n ≤ N) :
    (∃ f : Fintype (Copies T), @Fintype.card _ f = slots T) ∧ UniformGraph E T N n (Copies T) :=
  ⟨copies_count _,simultaneous (odd_only_compress t le)⟩

end Parity
