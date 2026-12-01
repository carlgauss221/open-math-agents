import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_48607978696883287 : terminalFermatRowGood4018 4021 48607978696883287 2 := by
  decide +kernel

theorem terminal_fermat_checked_4021_part2 :
    (terminalFermatRows4018 4021 |>.drop 4 |>.drop 4).all (fun row => decide (terminalFermatRowGood4018 4021 row.1 row.2)) = true := by
  change ([(48607978696883287,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4021 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_48607978696883287, Bool.and_true]

#print axioms terminal_fermat_checked_4021_part2

end OMA.Erdos1052Z11TerminalExclusion4018
