module
public import Parity.Recognizer

@[expose] public section
namespace Parity

-- A Boolean implementation of finite profile matrices.
structure Bits (Q L : Type) where
  cell : Q → Q → L → Bool

variable {Q L : Type}

def unpack (B : Bits Q L) : Mat Q L := ⟨fun x y l => B.cell x y l = true⟩

theorem bits_injective : Function.Injective (@unpack Q L) := by
  rintro ⟨A⟩ ⟨B⟩ e
  apply congrArg Bits.mk
  funext x y l
  apply Bool.eq_iff_iff.mpr
  exact Iff.of_eq (congrArg (fun M => M.edge x y l) e)

instance [Finite Q] [Finite L] : Finite (Bits Q L) :=
  Finite.of_injective unpack bits_injective

instance instDecidableEqBits [Fintype Q] [Fintype L] : DecidableEq (Bits Q L) := fun x y =>
  decidable_of_iff (x.cell = y.cell) ⟨fun e => by cases x; cases y; congr,congrArg Bits.cell⟩

variable [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L]
  [SemilatticeSup L] [OrderBot L]

def bitsOne : Bits Q L := ⟨fun x y l => decide (x = y ∧ l = ⊥)⟩

def bitsMul (a b : Bits Q L) : Bits Q L :=
  ⟨fun x y l => decide (∃ m u v, a.cell x m u = true ∧ b.cell m y v = true ∧ l = u ⊔ v)⟩

omit [Fintype Q] [Fintype L] in
theorem unpack_one : unpack (bitsOne : Bits Q L) = 1 := by
  apply mat_ext
  intro p q l
  exact decide_eq_true_iff ..

omit [DecidableEq Q] in
theorem unpack_mul (a b : Bits Q L) : unpack (bitsMul a b) = unpack a * unpack b := by
  apply mat_ext
  intro p q l
  exact decide_eq_true_iff ..

instance instMonoidBits : Monoid (Bits Q L) where
  one := bitsOne
  mul := bitsMul
  one_mul a := bits_injective (show unpack (bitsMul bitsOne a) = _ by
    rw [unpack_mul,unpack_one,one_mul])
  mul_one a := bits_injective (show unpack (bitsMul a bitsOne) = _ by
    rw [unpack_mul,unpack_one,mul_one])
  mul_assoc a b c := bits_injective (show unpack (bitsMul (bitsMul a b) c) =
      unpack (bitsMul a (bitsMul b c)) by simp only [unpack_mul,mul_assoc])

theorem unpack_prod (w : List (Bits Q L)) : unpack w.prod = (w.map unpack).prod := by
  induction w with
  | nil => exact unpack_one
  | cons a w ih =>
    rw [List.prod_cons,List.map_cons,List.prod_cons]
    exact (unpack_mul a w.prod).trans (by rw [ih])

def bitsSharp (test : L → Bool) (f : Bits Q L) :=
  let loops : Bits Q L := ⟨fun x y l => (x == y) && f.cell x y l && test l⟩
  f * loops * f

theorem unpack_sharp (test : L → Bool) (f : Bits Q L) :
    unpack (bitsSharp test f) = sharp (fun l => test l = true) (unpack f) := by
  let B : Bits Q L := ⟨fun x y l => (x == y) && f.cell x y l && test l⟩
  have eq : unpack B = loops (fun l => test l = true) (unpack f) := by
    apply mat_ext
    intro x y l
    simp [B,unpack,loops,and_assoc]
  change unpack (bitsMul (bitsMul f B) f) = _
  rw [unpack_mul,unpack_mul,eq]
  rfl

def noInc {C : Type} [Fintype C] {r : ℕ} (l : Label C r) :=
  decide (∀ c, l.2 c ≠ fin3_one)

omit [Fintype L] [DecidableEq L] [SemilatticeSup L] [OrderBot L] in
theorem compute_sharp {C : Type} [Fintype C] [DecidableEq C] {r : ℕ} (B : Bits Q (Label C r)) :
    unpack (bitsSharp noInc B) = sharp good (unpack B) := by
  rw [unpack_sharp]
  simp only [noInc,decide_eq_true_eq]
  rfl

end Parity
