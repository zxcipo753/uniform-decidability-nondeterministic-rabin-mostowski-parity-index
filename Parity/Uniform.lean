module
public import Parity.Witness
public import Parity.FiniteData

@[expose] public section
namespace Parity
namespace Pipeline

variable {D S Q I : Type} {r b d : ℕ}

def onRows {t s q m h : ℕ} (F : TreeCode t s q m h) :
    Program (Fin t) (Fin s) (Fin q) h where
  aut := interpretCode F
  test z a v := decide (∃ i, F.source i = z ∧ F.symbol i = a ∧ F.sons i = v)
  correct _ _ _ := decide_eq_true_iff ..
  bound z := (F.priority z).isLt

variable [Fintype I] [DecidableEq I]

def rabinProgram [DecidableEq D] [Fintype D] [DecidableEq Q]
    (G : Program D S Q r) (F : Pairs Q I) :
    Program D S (Q × Atlas (Option I) 4) (2*Depth (Option I) Empty 4+1) where
  aut := toParity G.aut F
  test q a v := G.test q.1 a (fun d => (v d).1) &&
    decide (∀ d, (v d).2 = (determinize (pairChoices F)).step q.2 q.1)
  correct q a v := by
    rw [Bool.and_eq_true,G.correct,decide_eq_true_eq]; rfl
  bound q := ((determinize (pairChoices F)).color q.2).isLt

-- A parity input uses the state priorities. A Rabin input uses the same
-- initial state and transition relation, and replaces the path condition.
inductive Input (D S Q I : Type) (r : ℕ) where
  | parity (G : Program D S Q r)
  | rabin (G : Program D S Q r) (F : Pairs Q I)

def language : Input D S Q I r → (List D → S) → Prop
  | .parity G => Lang G.aut
  | .rabin G F => RabinLang G.aut F

variable [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]
  [Nonempty D]

def decision (b d : ℕ) : Input D S Q I r → Bool
  | .parity G => indexDecision G b d
  | .rabin G F => indexDecision (rabinProgram G F) b d

theorem uniform_decision (A : Input D S Q I r) (bd : b ≤ d) :
    decision b d A = true ↔ Feasible (language A) b d := by
  cases A with
  | parity G => exact parity_decision G bd
  | rabin G F =>
    have e : Lang (rabinProgram G F).aut = RabinLang G.aut F :=
      funext fun t => propext (rabin_conversion G.aut F t)
    rw [decision,parity_decision _ bd,e,language]

variable [Encodable D] [Encodable S]

def construct (b d : ℕ) (bd : b ≤ d) : Input D S Q I r → Option (Target D S d)
  | .parity G => findTarget G b d bd
  | .rabin G F => findTarget (rabinProgram G F) b d bd

theorem uniform_index (A : Input D S Q I r) (bd : b ≤ d) :
    (decision b d A = true ↔ Feasible (language A) b d) ∧
    ((construct b d bd A).isSome = true ↔ Feasible (language A) b d) ∧
    ∀ W, construct b d bd A = some W →
      Uses (decodeTarget W).aut b d ∧ Lang (decodeTarget W).aut = language A := by
  refine ⟨uniform_decision A bd,?_⟩
  cases A with
  | parity G => exact index_witness G b d bd
  | rabin G F =>
    have e : Lang (rabinProgram G F).aut = RabinLang G.aut F :=
      funext fun t => propext (rabin_conversion G.aut F t)
    rw [construct,language,← e]
    exact index_witness _ _ _ bd

theorem finite_input {t s q m h p : ℕ} [NeZero t] (A : TreeCode t s q m h)
    (condition : Option (Pairs (Fin q) (Fin p))) (bd : b ≤ d) :
    let G : Input (Fin t) (Fin s) (Fin q) (Fin p) h :=
      condition.elim (.parity (onRows A)) (fun F => .rabin (onRows A) F)
    (decision b d G = true ↔ Feasible (language G) b d) ∧
    ((construct b d bd G).isSome = true ↔ Feasible (language G) b d) ∧
    ∀ W, construct b d bd G = some W →
      Uses (decodeTarget W).aut b d ∧ Lang (decodeTarget W).aut = language G :=
  uniform_index _ bd

end Pipeline
end Parity
