module
public import Parity.Forests
public import Parity.Trees
public import Mathlib.Data.Set.Card

@[expose] public section
namespace Parity
open scoped Classical

variable {G : Type} [Monoid G] [Finite G] {p s f u : G}

theorem left_multiple (pf : p*f = p) (low : Below f p) : ∃ a, a*p = f := by
  obtain ⟨a,b,h⟩ := low
  let I := Set.range (fun x => x*p)
  let J := Set.range (fun x => x*f)
  have sub : I ⊆ J := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x*p,by simp only [mul_assoc,pf]⟩
  have rev : J ⊆ (fun x => x*b) '' I := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x*a*p,⟨x*a,rfl⟩,by rw [h]; simp only [mul_assoc]⟩
  have eq := Set.eq_of_subset_of_ncard_le sub ((Set.ncard_le_ncard rev).trans Set.ncard_image_le)
  have z : f ∈ I := eq.symm ▸ (show f ∈ J from ⟨1,one_mul _⟩)
  exact z

theorem right_multiple (fs : f*s = s) (low : Below f s) : ∃ a, s*a = f := by
  obtain ⟨a,b,h⟩ := low
  let I := Set.range (fun x => s*x)
  let J := Set.range (fun x => f*x)
  have sub : I ⊆ J := by
    rintro _ ⟨x,rfl⟩
    exact ⟨s*x,by simp only [← mul_assoc,fs]⟩
  have rev : J ⊆ (fun x => a*x) '' I := by
    rintro _ ⟨x,rfl⟩
    exact ⟨s*(b*x),⟨b*x,rfl⟩,by rw [h]; simp only [mul_assoc]⟩
  have eq := Set.eq_of_subset_of_ncard_le sub ((Set.ncard_le_ncard rev).trans Set.ncard_image_le)
  have z : f ∈ I := eq.symm ▸ (show f ∈ J from ⟨1,mul_one _⟩)
  exact z

-- Cuts remember the prefix and suffix products. At repeated cuts the
-- intervening product is uniquely determined, and multiplying it twice
-- gives the same product.
theorem cut_unique (pf : p*f = p) (fs : f*s = s) (pu : p*u = p) (us : u*s = s)
    (lf : Below f (p*s)) (lu : Below u (p*s)) : f = u ∧ f*f = f := by
  obtain ⟨a,h⟩ := left_multiple pf (j_trans lf (below_product ..).1)
  obtain ⟨b,k⟩ := right_multiple us (j_trans lu (below_product ..).2)
  have left : f*u = f := by rw [← h,mul_assoc,pu]
  have right : f*u = u := by rw [← k,← mul_assoc,fs]
  exact ⟨left.symm.trans right,by rw [← h,mul_assoc,show p*(a*p) = p by rw [h,pf]]⟩

variable {Q C : Type} {r : ℕ}

def FitsCut (g : (Letter Q C r)) (x y : (Letter Q C r) × (Letter Q C r)) (f : (Letter Q C r)) :=
  x.1 * f = y.1 ∧ f * y.2 = x.2 ∧ x.1 * x.2 = g ∧ Below f g

-- The allowed set restricts internal cuts only.
inductive CutPath (leaf : List (Letter Q C r) → (Letter Q C r) → Prop) (g : (Letter Q C r)) (S : Finset ((Letter Q C r) × (Letter Q C r))) :
    (Letter Q C r) × (Letter Q C r) → (Letter Q C r) × (Letter Q C r) → List (Letter Q C r) → (Letter Q C r) → Prop where
  | one {x y A f} (atom : leaf A f) (ok : FitsCut g x y f) : CutPath leaf g S x y A f
  | more {x y z A B f h} (atom : leaf A f) (ok : FitsCut g x y f) (mem : y ∈ S)
      (tail : CutPath leaf g S y z B h) : CutPath leaf g S x z (A++B) (f*h)

variable {leaf : List (Letter Q C r) → (Letter Q C r) → Prop} {g : (Letter Q C r)} {S : Finset ((Letter Q C r) × (Letter Q C r))}
  {x y z : (Letter Q C r) × (Letter Q C r)} {A B : List (Letter Q C r)} {a b : (Letter Q C r)}

theorem path_fits (p : CutPath leaf g S x y A a) : FitsCut g x y a := by
  induction p with
  | one _ h => exact h
  | @more x y z A B f h _ t _ _ ih =>
    exact ⟨by rw [← mul_assoc,t.1,ih.1],by rw [mul_assoc,ih.2.1,t.2.1],
      t.2.2.1,j_trans (below_product ..).1 t.2.2.2⟩

theorem loop_product [Finite Q] [Finite C] (p : CutPath leaf g S x x A a)
    (q : CutPath leaf g S x x B b) : a = b ∧ a*a = a := by
  have u := path_fits p
  have v := path_fits q
  exact cut_unique u.1 u.2.1 v.1 v.2.1 (by rw [u.2.2.1]; exact u.2.2.2)
    (by rw [u.2.2.1]; exact v.2.2.2)

inductive Returns (leaf : List (Letter Q C r) → (Letter Q C r) → Prop) (g : (Letter Q C r)) (S : Finset ((Letter Q C r) × (Letter Q C r)))
    (z : (Letter Q C r) × (Letter Q C r)) : List (List (Letter Q C r)) → (Letter Q C r) → Prop where
  | nil : Returns leaf g S z [] 1
  | next {A a L b} (piece : CutPath leaf g S z z A a) (rest : Returns leaf g S z L b) :
    Returns leaf g S z (A::L) (a*b)

theorem remove_cut (p : CutPath leaf g (insert z S) x y A a) :
    CutPath leaf g S x y A a ∨
    ∃ B u L h C' v, CutPath leaf g S x z B u ∧ Returns leaf g S z L h ∧
      CutPath leaf g S z y C' v ∧ A = B ++ L.flatten ++ C' ∧ a = u * h * v := by
  induction p with
  | one t h => exact Or.inl (.one t h)
  | @more x j y A B f k t h mem _ ih =>
    rcases Finset.mem_insert.mp mem with rfl|m
    · rcases ih with q|⟨D,u,L,b,F,v,c,r,p,rfl,rfl⟩
      · exact Or.inr ⟨A,f,[],1,B,k,.one t h,.nil,q,by simp⟩
      · exact Or.inr ⟨A,f,D::L,u*b,F,v,.one t h,.next c r,p,by simp [mul_assoc]⟩
    · rcases ih with q|⟨D,u,L,b,F,v,c,r,p,rfl,rfl⟩
      · exact Or.inl (.more t h m q)
      · exact Or.inr ⟨A++D,f*u,L,b,F,v,.more t h m c,r,p,by simp [mul_assoc]⟩

end Parity
