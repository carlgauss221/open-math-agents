import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4009WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11TerminalExclusion4018 (terminalFermatRowGood4018)

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_301817304437 : terminalFermatRowGood4018 4012 301817304437 2 := by
  decide +kernel
private theorem witness_21615899310797 : terminalFermatRowGood4018 4012 21615899310797 2 := by
  decide +kernel
private theorem witness_345854388832997 : terminalFermatRowGood4018 4012 345854388832997 2 := by
  decide +kernel
private theorem witness_421638618255437 : terminalFermatRowGood4018 4012 421638618255437 2 := by
  decide +kernel

theorem terminal_fermat_checked_4012_part0 :
    (terminalFermatRows4009 4012 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4012 row.1 row.2)) = true := by
  change ([(301817304437,2), (21615899310797,2), (345854388832997,2), (421638618255437,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4012 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_301817304437,
      decide_eq_true witness_21615899310797,
      decide_eq_true witness_345854388832997,
      decide_eq_true witness_421638618255437, Bool.and_true]

#print axioms terminal_fermat_checked_4012_part0

end OMA.Erdos1052Z11TerminalExclusion4009
