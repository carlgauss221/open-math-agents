import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_2357947691 : terminalFermatRowGood4018 4018 2357947691 2 := by
  decide +kernel
private theorem witness_285311670611 : terminalFermatRowGood4018 4018 285311670611 2 := by
  decide +kernel
private theorem witness_345854388832997 : terminalFermatRowGood4018 4018 345854388832997 2 := by
  decide +kernel
private theorem witness_421638618255437 : terminalFermatRowGood4018 4018 421638618255437 2 := by
  decide +kernel

theorem terminal_fermat_checked_4018_part0 :
    (terminalFermatRows4018 4018 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4018 row.1 row.2)) = true := by
  change ([(2357947691,2), (285311670611,2), (345854388832997,2), (421638618255437,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4018 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_2357947691,
      decide_eq_true witness_285311670611,
      decide_eq_true witness_345854388832997,
      decide_eq_true witness_421638618255437, Bool.and_true]

#print axioms terminal_fermat_checked_4018_part0

end OMA.Erdos1052Z11TerminalExclusion4018
