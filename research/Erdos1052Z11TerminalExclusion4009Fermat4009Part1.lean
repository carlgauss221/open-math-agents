import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4009WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11TerminalExclusion4018 (terminalFermatRowGood4018)

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_1606875167669101 : terminalFermatRowGood4018 4009 1606875167669101 2 := by
  decide +kernel
private theorem witness_4638024800809807 : terminalFermatRowGood4018 4009 4638024800809807 2 := by
  decide +kernel
private theorem witness_28770761982670807 : terminalFermatRowGood4018 4009 28770761982670807 2 := by
  decide +kernel
private theorem witness_28770761984427727 : terminalFermatRowGood4018 4009 28770761984427727 2 := by
  decide +kernel

theorem terminal_fermat_checked_4009_part1 :
    (terminalFermatRows4009 4009 |>.drop 4).all (fun row => decide (terminalFermatRowGood4018 4009 row.1 row.2)) = true := by
  change ([(1606875167669101,2), (4638024800809807,2), (28770761982670807,2), (28770761984427727,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4009 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_1606875167669101,
      decide_eq_true witness_4638024800809807,
      decide_eq_true witness_28770761982670807,
      decide_eq_true witness_28770761984427727, Bool.and_true]

#print axioms terminal_fermat_checked_4009_part1

end OMA.Erdos1052Z11TerminalExclusion4009
