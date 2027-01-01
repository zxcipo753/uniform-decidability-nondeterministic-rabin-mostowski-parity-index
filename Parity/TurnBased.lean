module
public import Parity.WordDecision

@[expose] public section
namespace Parity
namespace Pipeline

variable {Q C : Type} {r : ℕ}
local notation "M" => B Q C r

-- A local move name is a code for one of the finitely many outgoing
-- edges. Duplicating an edge pads shorter nonempty menus.
structure Turns (X A Q C : Type) (r : ℕ) where
  root : X
  start : Q
  owns : X → Bool
  next : X → A → X
  label : X → A → B Q C r
  positive : ∀ x a u v l, (label x a).cell u v l = true → 0 < l.1.val

variable {X A : Type} (T : Turns X A Q C r)

def here : List A → X
  | [] => T.root
  | d :: v => T.next (here v) d

def plays (τ : List A → A) (a : ℕ → A) :=
  ∀ i, T.owns (here T (nodes a i)) = true → a i = τ (nodes a i)

def produced (a : ℕ → A) (i : ℕ) := unpack (T.label (here T (nodes a i)) (a i))

def picked (x : X) (a d : A) := if T.owns x then a else d

def alternate : WordGame X A A Q C r where
  root := T.root
  start := T.start
  next x a d := T.next x (picked T x a d)
  letter x a d := T.label x (picked T x a d)
  positive _ _ _ := T.positive _ _

def history (σ : List A → A) : List A → List A
  | [] => []
  | d::v =>
    let h := history σ v
    picked T (here T h) (σ h) d :: h

theorem actual_history (σ : List A → A) (δ : ℕ → A) :
    ∃ a, plays T σ a ∧ produced T a =
      unpack ∘ letters (alternate T) (σ ∘ history T σ) δ := by
  let H := history T σ
  let ν := σ ∘ H
  let a := fun i => picked T (here T (H (nodes δ i))) (ν (nodes δ i)) (δ i)
  have he : ∀ i, nodes a i = H (nodes δ i) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [nodes,ih]; rfl
  have se : ∀ i, state (alternate T) ν (nodes δ i) = here T (nodes a i) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [nodes,nodes,state,here,ih,he]
      rfl
  refine ⟨a,?_,?_⟩
  · intro i own
    rw [he] at own ⊢
    exact ite_eq_left own
  · change produced T a = unpack ∘ letters (alternate T) ν δ
    funext i
    unfold produced
    rw [Function.comp_apply,letters,se,he]
    rfl

theorem faithful_history (σ : List A → A) (a : ℕ → A) (h : plays T σ a) :
    produced T a = unpack ∘ letters (alternate T) σ a := by
  have e : ∀ i, picked T (here T (nodes a i)) (σ (nodes a i)) (a i) = a i := by
    intro i
    unfold picked
    split
    · exact (h i (by assumption)).symm
    · rfl
  have se : ∀ i, state (alternate T) σ (nodes a i) = here T (nodes a i) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [nodes,state,here,ih]
      exact congrArg (T.next _) (e i)
  funext i
  rw [Function.comp_apply,letters,se]
  exact congrArg (fun d => unpack (T.label _ d)) (e i).symm

variable [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]

def decideTurns [Fintype X] [Fintype A] [DecidableEq A] := decideGame (alternate T)

theorem turn_decision [Fintype X] [Fintype A] [DecidableEq A] :
    decideTurns T = true ↔ ∃ n : ℕ, ∃ σ : List A → A, ∀ a : ℕ → A,
      plays T σ a → AcceptsAt (produced T a) T.start n := by
  rw [decideTurns,word_decision]
  constructor
  · rintro ⟨n,σ,win⟩
    exact ⟨n,σ,fun a h => by rw [faithful_history T σ a h]; exact win a⟩
  · rintro ⟨n,σ,win⟩
    refine ⟨n,σ ∘ history T σ,fun δ => ?_⟩
    obtain ⟨a,h,e⟩ := actual_history T σ δ
    rw [← e]
    exact win a h

end Pipeline
end Parity
