module
public import Parity.Inclusion
public import Mathlib.Logic.Encodable.Pi

@[expose] public section
namespace Parity
namespace Pipeline

variable {D S Q : Type} {b d r : ℕ}

-- The first component is the number of states. The remaining components
-- give the distinguished initial state, colors, and a finite transition table.
abbrev Target (D S : Type) (d : ℕ) :=
  Σ n : ℕ, Fin n × (Fin n → Fin (d+1)) × (Fin n → S → (D → Fin n) → Bool)

def decodeTarget (W : Target D S d) : Program D S (Fin W.1) (d+1) where
  aut := ⟨W.2.1,fun q => (W.2.2.1 q).val,fun q a v => W.2.2.2 q a v = true⟩
  test := W.2.2.2
  correct _ _ _ := Iff.rfl
  bound q := (W.2.2.1 q).isLt

theorem reindex {R : Type} [Finite R] (A : TreeAut D S R) (uses : Uses A b d) :
    ∃ W : Target D S d, Uses (decodeTarget W).aut b d ∧ Lang (decodeTarget W).aut = Lang A := by
  classical
  let := Fintype.ofFinite R
  let e := Fintype.equivFin R
  let W : Target D S d := ⟨Fintype.card R,e A.start,
    fun q => ⟨_,Nat.lt_succ_of_le (uses (e.symm q)).2⟩,
    fun q a t => decide (A.edge (e.symm q) a (e.symm ∘ t))⟩
  refine ⟨W,fun q => uses (e.symm q),funext fun t => propext ?_⟩
  constructor
  · rintro ⟨x,⟨i,h⟩,w⟩
    change x [] = e A.start at i
    exact ⟨e.symm ∘ x,⟨by simp [i],fun v => of_decide_eq_true (h v)⟩,w⟩
  · rintro ⟨x,⟨i,h⟩,w⟩
    refine ⟨e ∘ x,⟨congrArg e i,?_⟩,?_⟩
    · intro v
      apply decide_eq_true
      simpa [Function.comp_def] using h v
    · intro u br
      change Wins (fun j => A.color (e.symm (e (x (u j)))))
      simpa only [Equiv.symm_apply_apply] using (show Wins (fun j => A.color (x (u j))) from w u br)

variable [Fintype D] [DecidableEq D] [Fintype S] [Fintype Q] [DecidableEq Q]
  (G : Program D S Q r)

def matchesTarget (b : ℕ) (W : Target D S d) :=
  decide (∀ q, b ≤ ((decodeTarget W).aut.color q)) && languageEqual (decodeTarget W) G

theorem matches_iff [Nonempty D] (b : ℕ) (W : Target D S d) :
    matchesTarget G b W = true ↔
      Uses (decodeTarget W).aut b d ∧ Lang (decodeTarget W).aut = Lang G.aut := by
  rw [matchesTarget,Bool.and_eq_true,decide_eq_true_eq,equal_iff]
  exact and_congr_left fun _ => ⟨fun h q => ⟨h q,Nat.le_of_lt_succ ((decodeTarget W).bound q)⟩,
    fun h q => (h q).1⟩

theorem witness_exists [Nonempty D] (ok : Feasible (Lang G.aut) b d) :
    ∃ W : Target D S d, matchesTarget G b W = true := by
  obtain ⟨R,fin,A,uses,e⟩ := ok
  obtain ⟨W,u,q⟩ := reindex A uses
  exact ⟨W,(matches_iff G _ _).mpr ⟨u,q.trans e⟩⟩

variable [Nonempty D] [DecidableEq S] [Encodable D] [Encodable S]

set_option synthInstance.maxSize 4096

def findTarget (b d : ℕ) (bd : b ≤ d) : Option (Target D S d) :=
  if yes : indexDecision G b d = true then
    some (Encodable.choose (witness_exists G ((parity_decision G bd).mp yes)))
  else none

theorem index_witness (b d : ℕ) (bd : b ≤ d) :
    ((findTarget G b d bd).isSome = true ↔ Feasible (Lang G.aut) b d) ∧
    ∀ W, findTarget G b d bd = some W →
      Uses (decodeTarget W).aut b d ∧ Lang (decodeTarget W).aut = Lang G.aut := by
  unfold findTarget
  split
  · rename_i yes
    refine ⟨iff_of_true rfl ((parity_decision G bd).mp yes),?_⟩
    rintro W h
    cases h
    exact (matches_iff G _ _).mp (Encodable.choose_spec (witness_exists G
      ((parity_decision G bd).mp yes)))
  · rename_i no
    exact ⟨iff_of_false (by simp) (fun h => no ((parity_decision G bd).mpr h)),by simp⟩

end Pipeline
end Parity
