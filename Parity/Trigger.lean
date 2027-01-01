module
public import Parity.BitMatrix

@[expose] public section
namespace Parity
variable {Q C : Type} {r k : ℕ} {g : (Letter Q C r)} {w : List (Letter Q C r)}

-- For the regular test any extra copies can be grouped into the third factor.
-- The separate, longer factorization is retained in the coverage argument.
theorem three_factors {L : List (List (Letter Q C r))} {f : (Letter Q C r)}
    (count : 3 ≤ L.length) (idem : f*f = f)
    (all : ∀ W ∈ L, W ≠ [] ∧ W.prod = f) :
    ∃ B C' D, L.flatten = B ++ C' ++ D ∧
      B.prod = f ∧ B ≠ [] ∧ C'.prod = f ∧ C' ≠ [] ∧ D.prod = f ∧ D ≠ [] := by
  match L with
  | [] | [_] | [_,_] => simp at count
  | B::C'::D::R =>
    have u := all B (by simp)
    have v := all C' (by simp)
    have t := all D (by simp)
    have z := identical_product (L := D::R) (by simp) idem
      (fun W j => (all W (by simp [j])).2)
    exact ⟨B,C',(D::R).flatten,by simp,u.2,u.1,v.2,v.1,z,by simp [t.1]⟩

theorem trigger_exact [DecidableEq (Letter Q C r)] :
    LongFactor 3 g w ↔ ∃ x f y, f*f = f ∧ Below g f ∧ Below f g ∧
      reads (factorReader x f y) w = true := by
  constructor
  · rintro ⟨P,L,S,f,rfl,k,idem,u,v,all⟩
    obtain ⟨B,C',D,e,z⟩ := three_factors k idem all
    exact ⟨P.prod,f,S.prod,idem,u,v,(factor_spec ..).mpr
      ⟨P,B,C',D,S,by simp [e],rfl,rfl,z⟩⟩
  · rintro ⟨x,f,y,idem,u,v,a⟩
    obtain ⟨P,B,C',D,S,rfl,_,_,b,hb,c,hc,d,hd⟩ := (factor_spec ..).mp a
    refine ⟨P,[B,C',D],S,f,by simp,le_rfl,idem,u,v,?_⟩
    intro W m
    simp at m
    rcases m with rfl|rfl|rfl
    · exact ⟨hb,b⟩
    · exact ⟨hc,c⟩
    · exact ⟨hd,d⟩

theorem pending_bound [Finite Q] [Finite C] [DecidableEq (Letter Q C r)] (three : 3 ≤ k)
    (all : ∀ f ∈ w, Below f g) (same : Below g w.prod)
    (no : ∀ x f y, f*f = f → Below g f → Below f g → reads (factorReader x f y) w ≠ true) :
    w.length ≤ k^(3*Nat.card ((Letter Q C r) × (Letter Q C r))) := by
  by_contra! large
  obtain ⟨P,L,S,f,e,m,t⟩ := long_product (by omega : 2 ≤ k) all same large
  obtain ⟨x,u,y,a,b,c,z⟩ := trigger_exact.mp (show LongFactor 3 g w from
    ⟨P,L,S,f,e,three.trans m,t⟩)
  exact no x u y a b c z

end Parity
