import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4009WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11TerminalExclusion4018 (terminalFermatRowGood4018)

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_421638618255437 : terminalFermatRowGood4018 4014 421638618255437 2 := by
  decide +kernel
private theorem witness_552363387055601 : terminalFermatRowGood4018 4014 552363387055601 2 := by
  decide +kernel
private theorem witness_6596844648150713 : terminalFermatRowGood4018 4014 6596844648150713 2 := by
  decide +kernel
private theorem witness_41848381048792637 : terminalFermatRowGood4018 4014 41848381048792637 2 := by
  decide +kernel

theorem terminal_fermat_checked_4014_part2 :
    (terminalFermatRows4009 4014 |>.drop 4 |>.drop 4).all (fun row => decide (terminalFermatRowGood4018 4014 row.1 row.2)) = true := by
  change ([(421638618255437,2), (552363387055601,2), (6596844648150713,2), (41848381048792637,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4014 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_421638618255437,
      decide_eq_true witness_552363387055601,
      decide_eq_true witness_6596844648150713,
      decide_eq_true witness_41848381048792637, Bool.and_true]

#print axioms terminal_fermat_checked_4014_part2

end OMA.Erdos1052Z11TerminalExclusion4009
