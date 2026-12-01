import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_178643795957 : terminalFermatRowGood4018 4020 178643795957 2 := by
  decide +kernel
private theorem witness_301817304437 : terminalFermatRowGood4018 4020 301817304437 2 := by
  decide +kernel
private theorem witness_2858292556493 : terminalFermatRowGood4018 4020 2858292556493 2 := by
  decide +kernel
private theorem witness_21615899312117 : terminalFermatRowGood4018 4020 21615899312117 2 := by
  decide +kernel

theorem terminal_fermat_checked_4020_part0 :
    (terminalFermatRows4018 4020 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4020 row.1 row.2)) = true := by
  change ([(178643795957,2), (301817304437,2), (2858292556493,2), (21615899312117,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4020 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_178643795957,
      decide_eq_true witness_301817304437,
      decide_eq_true witness_2858292556493,
      decide_eq_true witness_21615899312117, Bool.and_true]

#print axioms terminal_fermat_checked_4020_part0

end OMA.Erdos1052Z11TerminalExclusion4018
