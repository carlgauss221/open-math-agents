import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_632956763618757743 : terminalFermatRowGood4018 4022 632956763618757743 2 := by
  decide +kernel
private theorem witness_798218202426236273 : terminalFermatRowGood4018 4022 798218202426236273 2 := by
  decide +kernel

theorem terminal_fermat_checked_4022_part3 :
    (terminalFermatRows4018 4022 |>.drop 4 |>.drop 4 |>.drop 4).all (fun row => decide (terminalFermatRowGood4018 4022 row.1 row.2)) = true := by
  change ([(632956763618757743,2), (798218202426236273,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4022 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_632956763618757743,
      decide_eq_true witness_798218202426236273, Bool.and_true]

#print axioms terminal_fermat_checked_4022_part3

end OMA.Erdos1052Z11TerminalExclusion4018
