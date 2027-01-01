module
public import Parity.Trigger
public import Parity.Recurrence

@[expose] public section
namespace Parity
namespace Pipeline

variable {G : Type} [Monoid G]

theorem below_self (x : G) : Below x x := ⟨1,1,by simp⟩

theorem below_mem {x : G} {w : List G} (h : x ∈ w) : Below w.prod x := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem h
  exact ⟨a.prod,b.prod,by simp [mul_assoc]⟩

variable [Fintype G] [DecidableEq G]

instance (x y : G) : Decidable (Below x y) :=
  inferInstanceAs (Decidable (∃ a b : G, x = a * y * b))

def ideal (x : G) := Finset.univ.filter (fun y => Below y x)
def size (x : G) := (ideal x).card

theorem mem_ideal {x y : G} : x ∈ ideal y ↔ Below x y := by simp [ideal]

theorem size_range (x : G) : 0 < size x ∧ size x ≤ Fintype.card G :=
  ⟨Finset.card_pos.mpr ⟨x,mem_ideal.mpr (below_self x)⟩,Finset.card_le_univ _⟩

theorem ideal_sub {x y : G} (h : Below x y) : ideal x ⊆ ideal y :=
  fun _ m => mem_ideal.mpr (j_trans (mem_ideal.mp m) h)

theorem smaller {x y : G} (h : Below x y) : size x ≤ size y :=
  Finset.card_le_card (ideal_sub h)

theorem same_class {x y : G} (h : Below x y) (le : size y ≤ size x) : Below y x := by
  have e := Finset.eq_of_subset_of_card_le (ideal_sub h) le
  exact mem_ideal.mp (by rw [e]; exact mem_ideal.mpr (below_self y))

variable {Q C L : Type} {r : ℕ}

def bitEquiv : (Q → Q → L → Bool) ≃ Bits Q L := ⟨Bits.mk,Bits.cell,fun _ => rfl,fun _ => rfl⟩

instance instFintypeBits [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L] : Fintype (Bits Q L) :=
  Fintype.ofEquiv _ bitEquiv

noncomputable def pack (x : Mat Q L) : Bits Q L := by
  classical
  exact ⟨fun i j l => decide (x.edge i j l)⟩

theorem unpack_pack (x : Mat Q L) : unpack (pack x) = x := by
  apply mat_ext
  simp [pack,unpack]

theorem pack_unpack (a : Bits Q L) : pack (unpack a) = a :=
  bits_injective (unpack_pack _)

variable [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]

abbrev B (Q C : Type) (r : ℕ) := Bits Q (Label C r)

instance (priority := high) bFintype (Q C : Type) (r : ℕ)
    [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] : Fintype (B Q C r) :=
  @instFintypeBits Q (Label C r) _ _ _ _

instance (priority := high) bDecEq (Q C : Type) (r : ℕ)
    [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] : DecidableEq (B Q C r) :=
  @instDecidableEqBits Q (Label C r) _ _

instance (priority := high) bMonoid (Q C : Type) (r : ℕ)
    [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] : Monoid (B Q C r) :=
  @instMonoidBits Q (Label C r) _ _ _ _ _ _

theorem order_iff {x y : B Q C r} : Below x y ↔ Below (unpack x) (unpack y) := by
  have times : ∀ u v : B Q C r, unpack (u*v) = unpack u * unpack v := unpack_mul
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨_,_,by rw [times,times]⟩
  · rintro ⟨a,b,e⟩
    exact ⟨pack a,pack b,bits_injective (by rw [times,times,unpack_pack,unpack_pack,e])⟩

def unstable (x : B Q C r) :=
  ∃ f, Below x f ∧ Below f x ∧ f*f = f ∧ bitsSharp noInc f ≠ f

instance (x : B Q C r) : Decidable (unstable x) := by
  unfold unstable
  apply Fintype.decidableExistsFintype


theorem unstable_of_same {x y : B Q C r} (a : Below x y) (b : Below y x) (h : unstable x) :
    unstable y := by
  obtain ⟨f,u,v,k⟩ := h
  exact ⟨f,j_trans b u,j_trans v a,k⟩

theorem strict_drop {x f : B Q C r} (u : unstable x) (a : Below x f) (b : Below f x)
    (ff : f*f = f) : size (bitsSharp noInc f) < size x := by
  have times : ∀ y z : B Q C r, unpack (y*z) = unpack y * unpack z := unpack_mul
  obtain ⟨g,d,e,gg,ne⟩ := unstable_of_same a b u
  have idf : unpack f * unpack f = unpack f := by rw [← times,ff]
  have idg : unpack g * unpack g = unpack g := by rw [← times,gg]
  have nz : sharp good (unpack f) ≠ unpack f := by
    intro eq
    apply ne
    apply bits_injective
    rw [compute_sharp]
    exact (stable_class good idf idg (order_iff.mp d) (order_iff.mp e)).mp eq
  have drop := sharp_drop idf nz
  rw [← compute_sharp,← order_iff,← order_iff] at drop
  exact lt_of_not_ge (fun le => drop.2 (j_trans b (same_class (j_trans drop.1 b) le)))

end Pipeline
end Parity
