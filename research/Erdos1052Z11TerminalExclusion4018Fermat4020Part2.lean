import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_41848381048792637 : terminalFermatRowGood4018 4020 41848381048792637 2 := by
  decide +kernel
private theorem witness_315987967402605773 : terminalFermatRowGood4018 4020 315987967402605773 2 := by
  decide +kernel
private theorem witness_334787048092557797 : terminalFermatRowGood4018 4020 334787048092557797 2 := by
  decide +kernel
private theorem witness_3215979274224502973 : terminalFermatRowGood4018 4020 3215979274224502973 2 := by
  decide +kernel

theorem terminal_fermat_checked_4020_part2 :
    (terminalFermatRows4018 4020 |>.drop 4 |>.drop 4).all (fun row => decide (terminalFermatRowGood4018 4020 row.1 row.2)) = true := by
  change ([(41848381048792637,2), (315987967402605773,2), (334787048092557797,2), (3215979274224502973,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4020 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_41848381048792637,
      decide_eq_true witness_315987967402605773,
      decide_eq_true witness_334787048092557797,
      decide_eq_true witness_3215979274224502973, Bool.and_true]

#print axioms terminal_fermat_checked_4020_part2

end OMA.Erdos1052Z11TerminalExclusion4018
