module
public import Parity.FiniteData

@[expose] public section
namespace Parity

-- The second direction can force the odd recurrent state.
def branchingExample (bad : Bool) : TreeCode 2 1 2 2 2 where
  root := 0
  priority := id
  source := id
  symbol _ := 0
  sons q d := if bad && d == 1 then 1 else q

theorem examples_checked :
    nonemptyTree (branchingExample false) = true ∧
    nonemptyTree (branchingExample true) = false ∧
    (oddIndex (branchingExample true) 1).isSome = true ∧
    (oddIndex (branchingExample false) 1).isSome = false ∧
    nonemptyTree (emptyCode 2 1 0) = false := by
  decide

end Parity
