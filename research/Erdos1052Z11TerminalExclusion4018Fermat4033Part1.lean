import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_414998788171 : terminalFermatRowGood4018 4033 414998788171 2 := by
  decide +kernel
private theorem witness_2078764168447 : terminalFermatRowGood4018 4033 2078764168447 2 := by
  decide +kernel

theorem terminal_fermat_checked_4033_part1 :
    (terminalFermatRows4018 4033 |>.drop 4).all (fun row => decide (terminalFermatRowGood4018 4033 row.1 row.2)) = true := by
  change ([(414998788171,2), (2078764168447,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4033 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_414998788171,
      decide_eq_true witness_2078764168447, Bool.and_true]

#print axioms terminal_fermat_checked_4033_part1

end OMA.Erdos1052Z11TerminalExclusion4018
