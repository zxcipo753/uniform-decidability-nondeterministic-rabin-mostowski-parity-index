module
public import Parity.Order

@[expose] public section
namespace Parity
namespace Pipeline

variable {G : Type} [Monoid G] [Finite G] {x y a p : G}

-- In a finite monoid, a right factorization inside one ideal class reverses.
theorem reverse_right (h : ∃ z, x = a*z) (b : Below a x) : ∃ z, a = x*z := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨l,r,e⟩ := b
  let I := Set.range (fun t => a*z*t)
  let J := Set.range (fun t => a*t)
  have sub : I ⊆ J := by
    rintro _ ⟨t,rfl⟩
    exact ⟨z*t,(mul_assoc ..).symm⟩
  have rev : J ⊆ (fun t => l*t) '' I := by
    rintro _ ⟨t,rfl⟩
    exact ⟨a*z*(r*t),⟨r*t,rfl⟩,by dsimp; rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc l a z,← e]⟩
  have eq := Set.eq_of_subset_of_ncard_le sub ((Set.ncard_le_ncard rev).trans Set.ncard_image_le)
  have h : a ∈ I := eq.symm ▸ (show a ∈ J from ⟨1,mul_one _⟩)
  obtain ⟨t,e⟩ := h
  exact ⟨t,e.symm⟩

def Return (p a x : G) := p*x = p ∧ Below x p ∧ Below a x ∧ ∃ z, x = a*z

instance [Fintype G] [DecidableEq G] (p a x : G) : Decidable (Return p a x) := by
  unfold Return
  infer_instance

theorem return_unique (u : Return p a x) (v : Return p a y) : x = y := by
  obtain ⟨l,e⟩ := left_multiple u.1 u.2.1
  have xy : x*y = x := by rw [← e,mul_assoc,v.1]
  have xx : x*x = x := by rw [← e,mul_assoc,show p*(l*p)=p by rw [e,u.1]]
  obtain ⟨r,h⟩ := reverse_right u.2.2.2 u.2.2.1
  obtain ⟨t,f⟩ := v.2.2.2
  exact xy.symm.trans (by rw [f,h,← mul_assoc,← mul_assoc,xx])

variable {Q C : Type} {r : ℕ} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]

-- The prefix and the next arriving letter identify a unique return product.
-- A successful guess of the loop label is made by finite search at this cut.
def Hit (start : Q) (pre p a : B Q C r) :=
  ¬ unstable p ∧ ∃ x, Return p a x ∧ ∃ q l u,
    pre.cell start q l = true ∧ x.cell q q u = true ∧ noInc u = true ∧
    0 < u.1.val ∧ (u.1.val-1)%2 = 0

instance (start : Q) (pre p a : B Q C r) : Decidable (Hit start pre p a) := by
  unfold Hit
  refine @instDecidableAnd _ _ inferInstance ?_
  apply Fintype.decidableExistsFintype

theorem hit_iff {start : Q} {pre p a x : B Q C r} (t : Return p a x) :
    Hit start pre p a ↔ ¬ unstable p ∧ ∃ q l u,
      (unpack pre).edge start q l ∧ (unpack x).edge q q u ∧ good u ∧ EvenCode u := by
  simp only [Hit,unpack,noInc,decide_eq_true_eq,good,EvenCode]
  exact and_congr_right fun _ => ⟨fun ⟨y,s,h⟩ => return_unique s t ▸ h,fun h => ⟨x,t,h⟩⟩

end Pipeline
end Parity
