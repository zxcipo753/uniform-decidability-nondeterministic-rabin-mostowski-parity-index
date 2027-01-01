module
public import Parity.Shorten

@[expose] public section
namespace Parity

variable {Q C : Type} {r : ℕ}

-- A factorization tree of height at most h, with the words of its leaves
-- attached. Repeated children can have different underlying words.
inductive Forest (leaf : List (Letter Q C r) → Letter Q C r → Prop) :
    ℕ → List (Letter Q C r) → Letter Q C r → Prop where
  | tip {h A f} (mem : leaf A f) : Forest leaf h A f
  | pair {h A B f g} (left : Forest leaf h A f) (right : Forest leaf h B g) :
      Forest leaf (h+1) (A++B) (f*g)
  | many {h A B xs f} (ff : f*f = f) (first : Forest leaf h A f)
      (ne : xs ≠ []) (mid : ∀ W ∈ xs, Forest leaf h W f) (last : Forest leaf h B f) :
      Forest leaf (h+1) (A++xs.flatten++B) f

variable {leaf : List (Letter Q C r) → Letter Q C r → Prop}
  {A : List (Letter Q C r)} {f g : Letter Q C r} {h c : ℕ}

theorem below_product {G : Type} [Monoid G] (a b : G) : Below (a*b) a ∧ Below (a*b) b :=
  ⟨⟨1,b,by rw [one_mul]⟩,⟨a,1,by rw [mul_one]⟩⟩

theorem forest_below (tree : Forest leaf h A f) (bound : ∀ B x, leaf B x → Below x g) :
    Below f g := by
  induction tree with
  | tip m => exact bound _ _ m
  | pair _ _ a _ => exact j_trans (below_product _ _).1 a
  | many _ _ _ _ _ a _ _ => exact a

theorem stable_forest (tree : Forest leaf h A f) (low : Below g f)
    (single : ∀ B x, leaf B x → Below x g ∧ Realizes c B x)
    (stable : ∀ x, Below x g → Below g x → x*x = x → sharp good x = x) :
    Realizes (3^h*c) A f := by
  induction tree with
  | @tip h A x m =>
    intro p q l e
    obtain ⟨y,t⟩ := (single A x m).2 p q l e
    have pos : 0 < 3^h := Nat.pow_pos (by decide)
    exact ⟨y,raise_bound t (Nat.le_mul_of_pos_left c pos)⟩
  | @pair h A B x y _ _ a b =>
    have u := a (j_trans low (below_product x y).1)
    have v := b (j_trans low (below_product x y).2)
    intro p q l e
    obtain ⟨z,t⟩ := product_realizes u v p q l e
    refine ⟨z,raise_bound t ?_⟩
    rw [Nat.pow_succ,Nat.mul_comm (3^h) 3,Nat.mul_assoc]
    omega
  | @many h A B xs x ff first ne _ _ a mid b =>
    have high := forest_below first (fun W z m => (single W z m).1)
    have eq := stable x high low ff
    have z := sharp_realizes xs ne (a low) (b low) (fun W m => mid W m low)
    rw [eq] at z
    rw [Nat.pow_succ,Nat.mul_comm (3^h) 3,Nat.mul_assoc]
    exact z

end Parity
