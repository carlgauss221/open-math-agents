import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_421638618255437 : terminalFermatRowGood4018 4020 421638618255437 2 := by
  decide +kernel
private theorem witness_2615523816766157 : terminalFermatRowGood4018 4020 2615523816766157 2 := by
  decide +kernel
private theorem witness_4418907154262117 : terminalFermatRowGood4018 4020 4418907154262117 2 := by
  decide +kernel
private theorem witness_6596844648150713 : terminalFermatRowGood4018 4020 6596844648150713 2 := by
  decide +kernel

theorem terminal_fermat_checked_4020_part1 :
    (terminalFermatRows4018 4020 |>.drop 4 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4020 row.1 row.2)) = true := by
  change ([(421638618255437,2), (2615523816766157,2), (4418907154262117,2), (6596844648150713,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4020 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_421638618255437,
      decide_eq_true witness_2615523816766157,
      decide_eq_true witness_4418907154262117,
      decide_eq_true witness_6596844648150713, Bool.and_true]

#print axioms terminal_fermat_checked_4020_part1

end OMA.Erdos1052Z11TerminalExclusion4018
