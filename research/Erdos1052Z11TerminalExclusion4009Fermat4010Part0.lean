import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4009WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11TerminalExclusion4018 (terminalFermatRowGood4018)

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_19487171 : terminalFermatRowGood4018 4010 19487171 2 := by
  decide +kernel
private theorem witness_2357947691 : terminalFermatRowGood4018 4010 2357947691 2 := by
  decide +kernel
private theorem witness_28798484957 : terminalFermatRowGood4018 4010 28798484957 2 := by
  decide +kernel
private theorem witness_178643795957 : terminalFermatRowGood4018 4010 178643795957 2 := by
  decide +kernel

theorem terminal_fermat_checked_4010_part0 :
    (terminalFermatRows4009 4010 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4010 row.1 row.2)) = true := by
  change ([(19487171,2), (2357947691,2), (28798484957,2), (178643795957,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4010 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_19487171,
      decide_eq_true witness_2357947691,
      decide_eq_true witness_28798484957,
      decide_eq_true witness_178643795957, Bool.and_true]

#print axioms terminal_fermat_checked_4010_part0

end OMA.Erdos1052Z11TerminalExclusion4009
