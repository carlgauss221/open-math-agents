import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_1771561 : terminalFermatRowGood4018 4031 1771561 2 := by
  decide +kernel
private theorem witness_25937424601 : terminalFermatRowGood4018 4031 25937424601 2 := by
  decide +kernel
private theorem witness_50214853368691 : terminalFermatRowGood4018 4031 50214853368691 2 := by
  decide +kernel
private theorem witness_599713149831883 : terminalFermatRowGood4018 4031 599713149831883 2 := by
  decide +kernel

theorem terminal_fermat_checked_4031_part0 :
    (terminalFermatRows4018 4031 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4031 row.1 row.2)) = true := by
  change ([(1771561,2), (25937424601,2), (50214853368691,2), (599713149831883,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4031 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_1771561,
      decide_eq_true witness_25937424601,
      decide_eq_true witness_50214853368691,
      decide_eq_true witness_599713149831883, Bool.and_true]

#print axioms terminal_fermat_checked_4031_part0

end OMA.Erdos1052Z11TerminalExclusion4018
