import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4009WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11TerminalExclusion4018 (terminalFermatRowGood4018)

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_2858292556493 : terminalFermatRowGood4018 4014 2858292556493 2 := by
  decide +kernel
private theorem witness_22866405852917 : terminalFermatRowGood4018 4014 22866405852917 2 := by
  decide +kernel
private theorem witness_34522712143931 : terminalFermatRowGood4018 4014 34522712143931 2 := by
  decide +kernel
private theorem witness_146079560697191 : terminalFermatRowGood4018 4014 146079560697191 2 := by
  decide +kernel

theorem terminal_fermat_checked_4014_part1 :
    (terminalFermatRows4009 4014 |>.drop 4 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4014 row.1 row.2)) = true := by
  change ([(2858292556493,2), (22866405852917,2), (34522712143931,2), (146079560697191,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4014 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_2858292556493,
      decide_eq_true witness_22866405852917,
      decide_eq_true witness_34522712143931,
      decide_eq_true witness_146079560697191, Bool.and_true]

#print axioms terminal_fermat_checked_4014_part1

end OMA.Erdos1052Z11TerminalExclusion4009
