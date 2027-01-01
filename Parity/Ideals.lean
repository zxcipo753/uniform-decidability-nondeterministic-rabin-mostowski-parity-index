module
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Basic.Finite.Prod

@[expose] public section
namespace Parity

variable {G : Type} [Monoid G]

def Below (f g : G) := ∃ a b : G, f = a * g * b

theorem j_trans {x y z : G} (f : Below x y) (g : Below y z) : Below x z := by
  obtain ⟨a,b,rfl⟩ := f
  obtain ⟨c,d,rfl⟩ := g
  exact ⟨a*c,d*b,by simp only [mul_assoc]⟩

theorem absorption [Finite G] {f g : G} (ff : f*f = f) (gg : g*g = g)
    (fg : f*g = g) (gf : g*f = g) (same : Below f g) : f = g := by
  obtain ⟨a,b,e⟩ := same
  let I := {z : G // f*z = z}
  let u : I → I := fun z => ⟨g*b*z.val,by rw [← mul_assoc,← mul_assoc,fg]⟩
  have cancel : ∀ z : I, a*(u z).val = z.val := by
    intro z
    change a * (g*b*z.val) = z.val
    rw [← mul_assoc,← mul_assoc,← e,z.property]
  have inj : Function.Injective u := fun x y h =>
    Subtype.ext ((cancel x).symm.trans ((congrArg (fun v : I => a*v.val) h).trans (cancel y)))
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective inj ⟨f,ff⟩
  have r : g*b*z.val = f := congrArg Subtype.val hz
  calc
    f = g*b*z.val := r.symm
    _ = g*(g*b*z.val) := by rw [← mul_assoc,← mul_assoc,gg]
    _ = g := by rw [r,gf]

theorem factor_pair [Finite G] {f g : G} (ff : f*f = f) (gg : g*g = g)
    (fg : Below f g) (gf : Below g f) : ∃ a b, f = a*b ∧ g = b*a := by
  obtain ⟨x,y,e⟩ := gf
  let a := f*y*g
  let b := g*x*f
  have ba : b*a = g := by
    change g*x*f*(f*y*g) = g
    calc
      _ = g*x*(f*f)*y*g := by simp only [mul_assoc]
      _ = g*(x*f*y)*g := by rw [ff]; simp only [mul_assoc]
      _ = g := by rw [← e,gg,gg]
  have ag : a*g = a := by unfold a; rw [mul_assoc,gg]
  have gb : g*b = b := by unfold b; rw [← mul_assoc,← mul_assoc,gg]
  have fa : f*a = a := by unfold a; rw [← mul_assoc,← mul_assoc,ff]
  have bf : b*f = b := by unfold b; rw [mul_assoc,ff]
  have j : Below g (a*b) := ⟨b,a,by rw [← mul_assoc b a b,ba,gb,ba]⟩
  refine ⟨a,b,absorption ff ?_ ?_ ?_ (j_trans fg j),ba.symm⟩
  · rw [← mul_assoc,mul_assoc a b a,ba,ag]
  · rw [← mul_assoc,fa]
  · rw [mul_assoc,bf]

end Parity
