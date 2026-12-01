import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_14641 : terminalFermatRowGood4018 4029 14641 2 := by
  decide +kernel
private theorem witness_214358881 : terminalFermatRowGood4018 4029 214358881 2 := by
  decide +kernel
private theorem witness_109751736061 : terminalFermatRowGood4018 4029 109751736061 2 := by
  decide +kernel
private theorem witness_414998788171 : terminalFermatRowGood4018 4029 414998788171 2 := by
  decide +kernel

theorem terminal_fermat_checked_4029_part0 :
    (terminalFermatRows4018 4029 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4029 row.1 row.2)) = true := by
  change ([(14641,2), (214358881,2), (109751736061,2), (414998788171,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4029 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_14641,
      decide_eq_true witness_214358881,
      decide_eq_true witness_109751736061,
      decide_eq_true witness_414998788171, Bool.and_true]

#print axioms terminal_fermat_checked_4029_part0

end OMA.Erdos1052Z11TerminalExclusion4018
