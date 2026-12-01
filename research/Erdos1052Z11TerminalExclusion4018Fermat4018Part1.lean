import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_2615523816606437 : terminalFermatRowGood4018 4018 2615523816606437 2 := by
  decide +kernel
private theorem witness_4418907154262117 : terminalFermatRowGood4018 4018 4418907154262117 2 := by
  decide +kernel
private theorem witness_334787048092557797 : terminalFermatRowGood4018 4018 334787048092557797 2 := by
  decide +kernel
private theorem witness_505447028499293771 : terminalFermatRowGood4018 4018 505447028499293771 2 := by
  decide +kernel

theorem terminal_fermat_checked_4018_part1 :
    (terminalFermatRows4018 4018 |>.drop 4 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4018 row.1 row.2)) = true := by
  change ([(2615523816606437,2), (4418907154262117,2), (334787048092557797,2), (505447028499293771,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4018 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_2615523816606437,
      decide_eq_true witness_4418907154262117,
      decide_eq_true witness_334787048092557797,
      decide_eq_true witness_505447028499293771, Bool.and_true]

#print axioms terminal_fermat_checked_4018_part1

end OMA.Erdos1052Z11TerminalExclusion4018
