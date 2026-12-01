import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4009WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11TerminalExclusion4018 (terminalFermatRowGood4018)

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_301817304437 : terminalFermatRowGood4018 4010 301817304437 2 := by
  decide +kernel
private theorem witness_21615899310797 : terminalFermatRowGood4018 4010 21615899310797 2 := by
  decide +kernel
private theorem witness_22866405852917 : terminalFermatRowGood4018 4010 22866405852917 2 := by
  decide +kernel
private theorem witness_36519893836877 : terminalFermatRowGood4018 4010 36519893836877 2 := by
  decide +kernel

theorem terminal_fermat_checked_4010_part1 :
    (terminalFermatRows4009 4010 |>.drop 4 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4010 row.1 row.2)) = true := by
  change ([(301817304437,2), (21615899310797,2), (22866405852917,2), (36519893836877,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4010 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_301817304437,
      decide_eq_true witness_21615899310797,
      decide_eq_true witness_22866405852917,
      decide_eq_true witness_36519893836877, Bool.and_true]

#print axioms terminal_fermat_checked_4010_part1

end OMA.Erdos1052Z11TerminalExclusion4009
