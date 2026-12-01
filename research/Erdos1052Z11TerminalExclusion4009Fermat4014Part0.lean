import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4009WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11TerminalExclusion4018 (terminalFermatRowGood4018)

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_11 : terminalFermatRowGood4018 4014 11 2 := by
  decide +kernel
private theorem witness_23622252533 : terminalFermatRowGood4018 4014 23622252533 2 := by
  decide +kernel
private theorem witness_285311670611 : terminalFermatRowGood4018 4014 285311670611 2 := by
  decide +kernel
private theorem witness_1815336459893 : terminalFermatRowGood4018 4014 1815336459893 2 := by
  decide +kernel

theorem terminal_fermat_checked_4014_part0 :
    (terminalFermatRows4009 4014 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4014 row.1 row.2)) = true := by
  change ([(11,2), (23622252533,2), (285311670611,2), (1815336459893,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4014 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_11,
      decide_eq_true witness_23622252533,
      decide_eq_true witness_285311670611,
      decide_eq_true witness_1815336459893, Bool.and_true]

#print axioms terminal_fermat_checked_4014_part0

end OMA.Erdos1052Z11TerminalExclusion4009
