import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_1331 : terminalFermatRowGood4018 4030 1331 2 := by
  decide +kernel
private theorem witness_301817304437 : terminalFermatRowGood4018 4030 301817304437 2 := by
  decide +kernel
private theorem witness_21615899310797 : terminalFermatRowGood4018 4030 21615899310797 2 := by
  decide +kernel
private theorem witness_345854388832997 : terminalFermatRowGood4018 4030 345854388832997 2 := by
  decide +kernel

theorem terminal_fermat_checked_4030_part0 :
    (terminalFermatRows4018 4030 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4030 row.1 row.2)) = true := by
  change ([(1331,2), (301817304437,2), (21615899310797,2), (345854388832997,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4030 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_1331,
      decide_eq_true witness_301817304437,
      decide_eq_true witness_21615899310797,
      decide_eq_true witness_345854388832997, Bool.and_true]

#print axioms terminal_fermat_checked_4030_part0

end OMA.Erdos1052Z11TerminalExclusion4018
