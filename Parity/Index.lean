module
public import Parity.Guidance
public import Parity.Inspect

@[expose] public section
namespace Parity
namespace Pipeline

variable {D S Q : Type} {r b d : ℕ}
  [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q]
  [Fintype S] [DecidableEq S] (G : Program D S Q r)

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

def entrance (T : Term (Action D Q)) := (slotsData (Fintype.card Q) T).pick

def inspectorGame (b d : ℕ) :=
  inspect G (gameGuards G.aut r b d) (entrance (gameTerm G.aut r b d)) (d+1)

def testGuidable (b d : ℕ) := decideGame (asGame (inspectorGame G b d))

omit [Fintype S] [DecidableEq S] [DecidableEq D] [Fintype D] [Fintype Q] [DecidableEq Q] in
theorem game_bound (b d : ℕ) : ∀ m, output (gameTerm G.aut r b d) m < d+1 := by
  intro m
  have h := (syntax_parsed (readColor G.aut) b (r+1+(d+1)) (r+1) (d+1) le_rfl).2.1 m
  exact h.elim (fun e => e.symm ▸ Nat.zero_lt_succ _) id

theorem guidable_decision [Nonempty D] (fixed : Guidable G.aut) (bd : b ≤ d) :
    testGuidable G b d = true ↔ Feasible (Lang G.aut) b d := by
  let k := entrance (gameTerm G.aut r b d)
  rw [testGuidable,decide_branches,feasible_branch_iff le_rfl fixed
    (fun q => (G.bound q).le) bd k]
  exact exists_congr fun _ => ⟨property_to_branch G (gameGuards G.aut r b d) k (game_bound G b d),
    branch_to_property G (gameGuards G.aut r b d) k (game_bound G b d)⟩

def indexDecision (b d : ℕ) := testGuidable (dual (dual G)) b d

theorem parity_decision [Nonempty D] (bd : b ≤ d) :
    indexDecision G b d = true ↔ Feasible (Lang G.aut) b d := by
  obtain ⟨fixed,eq⟩ := presentation G
  rw [indexDecision,guidable_decision _ fixed bd,eq]

end Pipeline
end Parity
