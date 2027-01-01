module
public import Parity.Matrices

@[expose] public section
namespace Parity

abbrev Letter (Q C : Type) (r : ℕ) := Mat Q (Label C r)

def updateCounter (a : Fin 3) (x : ℕ) := if a = 2 then 0 else if a = 1 then x+1 else x

variable {Q C : Type} {r n k : ℕ}

def updateAll (u : Label C r) (x : C → ℕ) := fun c => updateCounter (u.2 c) (x c)

-- A letter is the finite transition relation at that input symbol. Positive
-- priority codes store the priority plus one, reserving zero for empty maxima.
inductive Travel (n : ℕ) :
    List (Letter Q C r) → Q → (C → ℕ) → Q → (C → ℕ) → Label C r → Prop where
  | nil {q x} (b : ∀ c, x c ≤ n) : Travel n [] q x q x ⊥
  | cons {a : Letter Q C r} {w p q z x y u v}
      (b : ∀ c, x c ≤ n) (e : a.edge p z u) (s : Travel n w z (updateAll u x) q y v) :
      Travel n (a :: w) p x q y (u ⊔ v)

variable {A B : List (Letter Q C r)} {p q z : Q} {x y w : C → ℕ} {u v : Label C r}
  {f g : Letter Q C r}

theorem travel_start (t : Travel n A p x q y u) : ∀ c, x c ≤ n := by
  cases t with
  | nil b => exact b
  | cons b _ _ => exact b

theorem travel_end (t : Travel n A p x q y u) : ∀ c, y c ≤ n := by
  induction t with
  | nil b => exact b
  | cons _ _ _ ih => exact ih

theorem travel_join (s : Travel n A p x z w u) (t : Travel n B z w q y v) :
    Travel n (A++B) p x q y (u ⊔ v) := by
  induction s with
  | nil => simpa using t
  | cons b e _ ih =>
    rw [sup_assoc]
    exact Travel.cons b e (ih t)

theorem travel_cut (t : Travel n (A++B) p x q y u) :
    ∃ z w l m, Travel n A p x z w l ∧ Travel n B z w q y m ∧ u = l ⊔ m := by
  induction A generalizing p x u with
  | nil => exact ⟨p,x,⊥,u,.nil (travel_start t),t,by simp⟩
  | cons a A ih =>
    cases t with
    | cons b e s =>
      obtain ⟨z,w,l,m,U,V,rfl⟩ := ih s
      exact ⟨z,w,_,m,.cons b e U,V,(sup_assoc ..).symm⟩

theorem travel_shape (t : Travel n A p x q y u) (c : C) :
    (u.2 c = 0 → x c = y c) ∧ (u.2 c = 1 → x c < y c) := by
  induction t with
  | nil => simp; decide
  | @cons a B p q z x y l v b e s ih =>
    change (max (l.2 c) (v.2 c) = 0 → _) ∧ (max (l.2 c) (v.2 c) = 1 → _)
    unfold updateAll updateCounter at ih
    rw [max_def]
    split_ifs at ih ⊢ <;> omega

theorem closed_good (t : Travel n A p x p x u) : good u :=
  fun c eq => (Nat.lt_irrefl _) ((travel_shape t c).2 eq)

-- Replaying with an initial excess of at most k raises the cost by at most k.
-- A coordinate loses the excess as soon as that coordinate resets.
theorem travel_shift (t : Travel n A p x q y u) (w : C → ℕ)
    (hw : ∀ c, w c ≤ x c + k) :
    ∃ z, Travel (n+k) A p w q z u ∧
      ∀ c, z c ≤ y c + k ∧ (u.2 c = 2 ∨ w c ≤ x c → z c ≤ y c) := by
  induction t generalizing w k with
  | nil b =>
    exact ⟨w,.nil (fun c => (hw c).trans (Nat.add_le_add_right (b c) _)),
      fun c => ⟨hw c,by change (0 : Fin 3) = 2 ∨ _ → _; omega⟩⟩
  | @cons a B p q z x y l v b e s ih =>
    have step : ∀ c, updateAll l w c ≤ updateAll l x c + k := by
      intro c
      have := hw c
      unfold updateAll updateCounter
      split_ifs <;> omega
    obtain ⟨out,path,endb⟩ := ih _ step
    refine ⟨out,.cons (fun c => (hw c).trans (Nat.add_le_add_right (b c) _)) e path,fun c =>
      ⟨(endb c).1,?_⟩⟩
    change max (l.2 c) (v.2 c) = 2 ∨ w c ≤ x c → _
    intro eq
    apply (endb c).2
    rw [max_def] at eq
    unfold updateAll updateCounter
    split_ifs at eq ⊢ <;> omega

end Parity
