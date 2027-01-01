module
public import Parity.Pump
public import Mathlib.Order.Monotone.Basic

@[expose] public section
namespace Parity

variable {Q A : Type}

def Streett (G : Q → A → Q → Prop) (q : Q) (input output : A → Prop) :=
  ∀ (x : ℕ → Q) (u : ℕ → A), x 0 = q → (∀ i, G (x i) (u i) (x (i+1))) →
    Often (fun i => input (u i)) → Often (fun i => output (u i))

theorem fair_cycle {G : Q → A → Q → Prop} {q : Q} {input output : A → Prop}
    (fair : Streett G q input output) {x : ℕ → Q} {u : ℕ → A}
    (init : x 0 = q) (steps : ∀ i, G (x i) (u i) (x (i+1)))
    {i j : ℕ} (lt : i < j) (eq : x i = x j) (arrive : input (u i))
    (quiet : ∀ k, i ≤ k → k < j → ¬ output (u k)) : False := by
  let f := cursor i j
  have valid : ∀ n, G (x (f n)) (u (f n)) (x (f (n+1))) := by
    intro n
    have e : x (f (n+1)) = x (f n + 1) := by
      unfold f
      rw [cursor]
      split
      · rename_i l
        rw [l,eq]
      · rfl
    rw [e]
    exact steps _
  have many : Often (fun n => input (u (f n))) := by
    intro k
    obtain ⟨m,l,z⟩ := cursor_hit lt le_rfl lt k
    exact ⟨m,l,by simp only [f,z,arrive]⟩
  obtain ⟨k,hk,z⟩ := fair (x ∘ f) (u ∘ f) init valid many i
  obtain ⟨a,b⟩ := cursor_bounds lt k
  exact quiet _ (by omega) a z

theorem arrivals_bound [Fintype Q] {G : Q → A → Q → Prop} {q : Q} {input output : A → Prop}
    (fair : Streett G q input output) {x : ℕ → Q} {u : ℕ → A}
    (init : x 0 = q) (steps : ∀ i, G (x i) (u i) (x (i+1)))
    {a b k : ℕ} (times : Fin k → ℕ) (order : StrictMono times)
    (arrivals : ∀ i, a ≤ times i ∧ times i < b ∧ input (u (times i)))
    (quiet : ∀ j, a ≤ j → j < b → ¬ output (u j)) : k ≤ Fintype.card Q := by
  by_contra! fail
  have size : Fintype.card Q < Fintype.card (Fin k) := by simpa using fail
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (x ∘ times) size
  have aux : ∀ m l, m < l → x (times m) = x (times l) → False := by
    intro m l ml same
    exact fair_cycle fair init steps (order ml) same (arrivals m).2.2 (fun z u v =>
      quiet z ((arrivals m).1.trans u) (v.trans (arrivals l).2.1))
  rcases lt_or_gt_of_ne ne with e|e
  · exact aux i j e eq
  · exact aux j i e eq.symm

end Parity
