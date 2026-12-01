import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_4418907154262117 : terminalFermatRowGood4018 4024 4418907154262117 2 := by
  decide +kernel
private theorem witness_41848261319614013 : terminalFermatRowGood4018 4024 41848261319614013 2 := by
  decide +kernel

theorem terminal_fermat_checked_4024_part1 :
    (terminalFermatRows4018 4024 |>.drop 4).all (fun row => decide (terminalFermatRowGood4018 4024 row.1 row.2)) = true := by
  change ([(4418907154262117,2), (41848261319614013,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4024 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_4418907154262117,
      decide_eq_true witness_41848261319614013, Bool.and_true]

#print axioms terminal_fermat_checked_4024_part1

end OMA.Erdos1052Z11TerminalExclusion4018
