import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4009WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11TerminalExclusion4018 (terminalFermatRowGood4018)

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_345853399335653 : terminalFermatRowGood4018 4016 345853399335653 2 := by
  decide +kernel

theorem terminal_fermat_checked_4016_part0 :
    (terminalFermatRows4009 4016).all (fun row => decide (terminalFermatRowGood4018 4016 row.1 row.2)) = true := by
  change ([(345853399335653,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4016 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_345853399335653, Bool.and_true]

#print axioms terminal_fermat_checked_4016_part0

end OMA.Erdos1052Z11TerminalExclusion4009
