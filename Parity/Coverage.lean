module
public import Parity.Shorten
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Parity
open scoped Classical

abbrev Boundary (Q C : Type) (n : ℕ) := Q × (C → Fin (n+1))

variable {Q C : Type} [Fintype Q] [Fintype C] {n r : ℕ} {f : Letter Q C r}

-- Each previously seen boundary has an actual path to the current cut,
-- and entries for both nonempty pieces of the prefix split at that boundary.
def Past (n : ℕ) (f : Letter Q C r) (p z : Q) (x : C → ℕ) (l : Label C r)
    (seen : Finset (Boundary Q C n)) :=
  ∀ a ∈ seen, ∃ v u A, f.edge p a.1 v ∧ f.edge a.1 z u ∧
    Travel n A a.1 (fun c => (a.2 c).val) z x u ∧ l = v ⊔ u

theorem cover_suffix (ff : f*f = f) (p q : Q) (y : C → ℕ)
    (xs : List (List (Letter Q C r))) (cover : ∀ W ∈ xs, Covers n W f)
    (seen : Finset (Boundary Q C n))
    (large : Fintype.card (Boundary Q C n) < seen.card + xs.length)
    (z : Q) (x : C → ℕ) (l u : Label C r) (pre : f.edge p z l)
    (old : Past n f p z x l seen) (t : Travel n xs.flatten z x q y u) :
    (sharp good f).edge p q (l ⊔ u) := by
  classical
  induction xs generalizing seen z x l u with
  | nil =>
    exact False.elim (Nat.not_lt_of_ge (Finset.card_le_univ seen) large)
  | cons W ws ih =>
    let a : Boundary Q C n := (z,fun c => ⟨x c,Nat.lt_succ_of_le (travel_start t c)⟩)
    by_cases visited : a ∈ seen
    · obtain ⟨v,d,A,U,D,path,e⟩ := old a visited
      have G : good d := closed_good (p := z) (x := x) path
      have B := covers_many ff (W::ws) (by simp) cover _ _ _ _ _ t
      exact (sharp_entry ..).mpr ⟨z,v,d,u,U,D,G,B,by rw [e]⟩
    · have count : Fintype.card (Boundary Q C n) < (insert a seen).card + ws.length := by
        rw [Finset.card_insert_of_notMem visited]
        rw [List.length_cons] at large
        omega
      rw [List.flatten_cons] at t
      obtain ⟨z',x',b,c,s,r,rfl⟩ := travel_cut t
      have B := cover W (by simp) _ _ _ _ _ s
      rw [← sup_assoc]
      refine ih (fun V m => cover V (by simp [m])) (insert a seen) count
        z' x' _ c (idem_join ff pre B) ?_ r
      intro j hj
      rcases Finset.mem_insert.mp hj with eq|mem
      · subst j
        exact ⟨l,b,W,pre,B,s,rfl⟩
      · obtain ⟨v,d,A,U,D,path,e⟩ := old j mem
        exact ⟨v,d ⊔ b,A++W,U,idem_join ff D B,travel_join path s,by rw [e,sup_assoc]⟩

theorem sharp_covers (ff : f*f = f) (xs : List (List (Letter Q C r)))
    (cover : ∀ W ∈ xs, Covers n W f)
    (long : Fintype.card Q * (n+1)^Fintype.card C + 2 ≤ xs.length) :
    Covers n xs.flatten (sharp good f) := by
  classical
  cases xs with
  | nil => simp at long
  | cons W ws =>
    intro p x q y l t
    rw [List.flatten_cons] at t
    obtain ⟨z,w,u,v,U,V,rfl⟩ := travel_cut t
    refine cover_suffix ff p q y ws (fun B m => cover B (by simp [m])) ∅ ?_
      z w u v (cover W (by simp) _ _ _ _ _ U) (by simp [Past]) V
    simp [Boundary]
    rw [List.length_cons] at long
    omega

end Parity
