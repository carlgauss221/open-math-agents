import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_23622252533 : terminalFermatRowGood4018 4022 23622252533 2 := by
  decide +kernel
private theorem witness_23622320117 : terminalFermatRowGood4018 4022 23622320117 2 := by
  decide +kernel
private theorem witness_178643795957 : terminalFermatRowGood4018 4022 178643795957 2 := by
  decide +kernel
private theorem witness_301817304437 : terminalFermatRowGood4018 4022 301817304437 2 := by
  decide +kernel

theorem terminal_fermat_checked_4022_part0 :
    (terminalFermatRows4018 4022 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4022 row.1 row.2)) = true := by
  change ([(23622252533,2), (23622320117,2), (178643795957,2), (301817304437,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4022 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_23622252533,
      decide_eq_true witness_23622320117,
      decide_eq_true witness_178643795957,
      decide_eq_true witness_301817304437, Bool.and_true]

#print axioms terminal_fermat_checked_4022_part0

end OMA.Erdos1052Z11TerminalExclusion4018
