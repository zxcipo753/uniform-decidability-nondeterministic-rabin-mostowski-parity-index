module
public import Parity.UniformForest

@[expose] public section
namespace Parity
open scoped Classical

variable {Q C : Type} {r h k : ℕ} {g a : (Letter Q C r)} {A B : List (Letter Q C r)}

def AtomAt (g : (Letter Q C r)) (A : List (Letter Q C r)) (a : (Letter Q C r)) := A = [a] ∧ Below a g

def LongFactor (k : ℕ) (g : (Letter Q C r)) (A : List (Letter Q C r)) :=
  ∃ (P : List (Letter Q C r)) (L : List (List (Letter Q C r))) (S : List (Letter Q C r)) (f : (Letter Q C r)),
    A = P ++ L.flatten ++ S ∧ k ≤ L.length ∧ f*f = f ∧ Below g f ∧ Below f g ∧
    ∀ W ∈ L, W ≠ [] ∧ W.prod = f

theorem inside_long (t : LongFactor k g B) (sub : ∃ P S, A = P ++ B ++ S) :
    LongFactor k g A := by
  obtain ⟨P,L,S,f,rfl,u⟩ := t
  obtain ⟨X,Y,rfl⟩ := sub
  exact ⟨X++P,L,S++Y,f,by simp,u⟩

theorem identical_product {L : List (List (Letter Q C r))} (ne : L ≠ []) (aa : a*a = a)
    (all : ∀ W ∈ L, W.prod = a) : L.flatten.prod = a := by
  induction L with
  | nil => contradiction
  | cons W L ih =>
    rw [List.flatten_cons,List.prod_append,all W (by simp)]
    by_cases e : L = []
    · simp [e]
    rw [ih e (fun B m => all B (by simp [m])),aa]

theorem forest_evaluates (p : Forest (AtomAt g) h A a) : A ≠ [] ∧ A.prod = a := by
  induction p with
  | tip t => simp [t.1]
  | pair _ _ u v => simp [u.1,u.2,v.2]
  | many eq _ ne _ _ l mid t =>
    have z := identical_product ne eq (fun W m => (mid W m).2)
    simp [l.1,l.2,z,t.2,eq]

theorem flatten_bound {Z : Type} (xs : List (List Z)) (n : ℕ) (bd : ∀ x ∈ xs, x.length ≤ n) :
    xs.flatten.length ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := bd x (by simp)
    have b := ih (fun y m => bd y (by simp [m]))
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem forest_long (t : Forest (AtomAt g) h A a) (low : Below g a) (two : 2 ≤ k)
    (no : ¬ LongFactor k g A) : A.length ≤ k^h := by
  induction t with
  | tip p =>
    rw [p.1,List.length_singleton]
    exact Nat.pow_pos (by omega)
  | @pair h A B x y _ _ l r =>
    have u := l (j_trans low (below_product ..).1)
      (fun bad => no (inside_long bad ⟨[],B,by simp⟩))
    have v := r (j_trans low (below_product ..).2)
      (fun bad => no (inside_long bad ⟨A,[],by simp⟩))
    rw [List.length_append,Nat.pow_succ]
    exact (Nat.add_le_add u v).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ two)
  | @many h A B xs f ff first ne mid last l m r =>
    let L := A :: (xs ++ [B])
    have flat : L.flatten = A ++ xs.flatten ++ B := by simp [L]
    have sub : ∀ W ∈ L, ¬ LongFactor k g W := by
      intro W j bad
      obtain ⟨P,S,e⟩ := List.append_of_mem j
      apply no
      apply inside_long bad
      exact ⟨P.flatten,S.flatten,by rw [← flat,e]; simp⟩
    have count : L.length ≤ k := by
      by_contra! large
      refine no ⟨[],L,[],f,by simp [flat],large.le,ff,low,
        forest_below first (fun _ _ v => v.2),?_⟩
      intro W j
      apply forest_evaluates (g := g) (h := h)
      simp [L] at j
      rcases j with rfl|j|rfl
      · exact first
      · exact mid W j
      · exact last
    rw [← flat,Nat.pow_succ,Nat.mul_comm]
    refine (flatten_bound L (k^h) ?_).trans (Nat.mul_le_mul_right _ count)
    intro W j
    have z := sub W j
    simp [L] at j
    rcases j with rfl|j|rfl
    · exact l low z
    · exact m W j low z
    · exact r low z

theorem list_pieces (ne : A ≠ []) (all : ∀ f ∈ A, Below f g) : Pieces (AtomAt g) A A.prod := by
  induction A with
  | nil => contradiction
  | cons f A ih =>
    have t : AtomAt g [f] f := ⟨rfl,all _ (by simp)⟩
    by_cases e : A = []
    · simpa [e] using (Pieces.one t)
    rw [List.prod_cons]
    exact Pieces.more t (ih e (fun a u => all a (by simp [u])))

theorem long_product [Finite Q] [Finite C] (two : 2 ≤ k)
    (all : ∀ f ∈ A, Below f g) (same : Below g A.prod)
    (large : k^(3*Nat.card ((Letter Q C r) × (Letter Q C r))) < A.length) : LongFactor k g A := by
  have ne : A ≠ [] := by rintro rfl; simp at large
  have t := uniform_forest (list_pieces ne all) (fun _ _ h => h.2) same
  exact by_contradiction fun no => large.not_ge (forest_long t same two no)

end Parity
