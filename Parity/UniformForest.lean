module
public import Parity.CutPairs

@[expose] public section
namespace Parity
open scoped Classical

variable {Q C : Type} {r n h : ℕ}
  {leaf : List (Letter Q C r) → (Letter Q C r) → Prop} {g : (Letter Q C r)} {S : Finset ((Letter Q C r) × (Letter Q C r))}
  {x y z : (Letter Q C r) × (Letter Q C r)} {A B : List (Letter Q C r)} {a b : (Letter Q C r)} {L : List (List (Letter Q C r))}

theorem forest_raise (p : Forest leaf h A a) : Forest leaf (h+1) A a := by
  induction p with
  | tip t => exact .tip t
  | pair _ _ l r => exact .pair l r
  | many e _ ne _ _ first mid last => exact .many e first ne mid last

theorem returns_constant [Finite Q] [Finite C] (p : Returns leaf g S z L b) (ne : L ≠ []) :
    b*b = b ∧ ∀ A ∈ L, CutPath leaf g S z z A b := by
  induction p with
  | nil => contradiction
  | @next A a L b piece rest ih =>
    have idem := (loop_product piece piece).2
    by_cases empty : L = []
    · subst L
      cases rest
      rw [mul_one]
      exact ⟨idem,by simpa using piece⟩
    obtain ⟨B,m⟩ := List.exists_mem_of_ne_nil L empty
    have all := (ih empty).2
    have eq := (loop_product piece (all B m)).1
    subst b
    rw [idem]
    refine ⟨idem,fun W j => ?_⟩
    rcases List.mem_cons.mp j with rfl|t
    · exact piece
    · exact all W t

theorem forest_repeat (ne : L ≠ []) (idem : b*b = b)
    (all : ∀ W ∈ L, Forest leaf h W b) : Forest leaf (h+1) L.flatten b := by
  cases L with
  | nil => contradiction
  | cons W L =>
    have first := all W (by simp)
    by_cases e : L = []
    · simpa [e] using forest_raise first
    obtain ⟨xs,F,eq⟩ : ∃ xs F, L = xs ++ [F] :=
      ⟨L.dropLast,L.getLast e,(List.dropLast_append_getLast e).symm⟩
    subst L
    have last := all F (by simp)
    by_cases u : xs = []
    · subst xs
      have t := Forest.pair first last
      rw [idem] at t
      simpa using t
    have tree := Forest.many idem first u (fun X m => all X (by simp [m])) last
    simpa using tree

theorem path_forest [Finite Q] [Finite C] (p : CutPath leaf g S x y A a) :
    Forest leaf (3*S.card) A a := by
  induction S using Finset.induction_on generalizing x y A a with
  | empty =>
    cases p with
    | one t _ => exact .tip t
    | more _ _ m _ => simp at m
  | @insert z S fresh ih =>
    rw [Finset.card_insert_of_notMem fresh,show 3*(S.card+1) = 3*S.card+1+1+1 by omega]
    rcases remove_cut p with t|⟨B,u,L,b,F,v,l,c,r,rfl,rfl⟩
    · exact forest_raise (forest_raise (forest_raise (ih t)))
    have left := ih l
    have right := ih r
    by_cases e : L = []
    · subst L
      cases c
      rw [mul_one,List.flatten_nil,List.append_nil]
      exact forest_raise (forest_raise (.pair left right))
    obtain ⟨idem,all⟩ := returns_constant c e
    have mid := forest_repeat e idem (fun W m => ih (all W m))
    exact .pair (.pair (forest_raise left) mid) (forest_raise (forest_raise right))

-- The data at the leaves are actual nonempty blocks and their summaries.
inductive Pieces (leaf : List (Letter Q C r) → (Letter Q C r) → Prop) : List (Letter Q C r) → (Letter Q C r) → Prop where
  | one {W f} (atom : leaf W f) : Pieces leaf W f
  | more {W U f t} (atom : leaf W f) (tail : Pieces leaf U t) : Pieces leaf (W++U) (f*t)

theorem pieces_cut [Fintype (Letter Q C r)] (p : Pieces leaf A a) (low : ∀ W f, leaf W f → Below f g)
    (s t : (Letter Q C r)) (eq : s*a*t = g) : CutPath leaf g Finset.univ (s,a*t) (s*a,t) A a := by
  induction p generalizing s t with
  | one atom => exact .one atom ⟨rfl,rfl,by dsimp; rw [← mul_assoc,eq],low _ _ atom⟩
  | @more A B a b atom _ ih =>
    rw [mul_assoc a b t,← mul_assoc s a b]
    rw [← mul_assoc s a b] at eq
    have h := ih (s*a) t eq
    exact .more atom ⟨rfl,rfl,by dsimp; simp only [← mul_assoc,eq],low _ _ atom⟩
      (Finset.mem_univ _) h

theorem uniform_forest [Finite Q] [Finite C] (p : Pieces leaf A a)
    (low : ∀ W f, leaf W f → Below f g) (same : Below g a) :
    Forest leaf (3*Nat.card ((Letter Q C r) × (Letter Q C r))) A a := by
  let := Fintype.ofFinite (Letter Q C r)
  obtain ⟨s,t,e⟩ := same
  have h := path_forest (pieces_cut p low s t e.symm)
  simpa only [Finset.card_univ,Nat.card_eq_fintype_card] using h

theorem stable_product [Finite Q] [Finite C] (p : Pieces leaf A a) (same : Below g a)
    (single : ∀ W f, leaf W f → Below f g ∧ Realizes n W f)
    (stable : ∀ f, Below f g → Below g f → f*f = f → sharp good f = f) :
    Realizes (3^(3*Nat.card ((Letter Q C r) × (Letter Q C r)))*n) A a :=
  stable_forest (uniform_forest p (fun W f t => (single W f t).1) same) same single stable

end Parity
