import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_2858292556493 : terminalFermatRowGood4018 4032 2858292556493 2 := by
  decide +kernel
private theorem witness_219655711647053 : terminalFermatRowGood4018 4032 219655711647053 2 := by
  decide +kernel
private theorem witness_345854388832997 : terminalFermatRowGood4018 4032 345854388832997 2 := by
  decide +kernel

theorem terminal_fermat_checked_4032_part0 :
    (terminalFermatRows4018 4032).all (fun row => decide (terminalFermatRowGood4018 4032 row.1 row.2)) = true := by
  change ([(2858292556493,2), (219655711647053,2), (345854388832997,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4032 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_2858292556493,
      decide_eq_true witness_219655711647053,
      decide_eq_true witness_345854388832997, Bool.and_true]

#print axioms terminal_fermat_checked_4032_part0

end OMA.Erdos1052Z11TerminalExclusion4018
