import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4009WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11TerminalExclusion4018 (terminalFermatRowGood4018)

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_1 : terminalFermatRowGood4018 4013 1 3 := by
  decide +kernel
private theorem witness_14641 : terminalFermatRowGood4018 4013 14641 2 := by
  decide +kernel
private theorem witness_3138428376721 : terminalFermatRowGood4018 4013 3138428376721 2 := by
  decide +kernel
private theorem witness_237774892418767 : terminalFermatRowGood4018 4013 237774892418767 2 := by
  decide +kernel

theorem terminal_fermat_checked_4013_part0 :
    (terminalFermatRows4009 4013).all (fun row => decide (terminalFermatRowGood4018 4013 row.1 row.2)) = true := by
  change ([(1,3), (14641,2), (3138428376721,2), (237774892418767,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4013 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_1,
      decide_eq_true witness_14641,
      decide_eq_true witness_3138428376721,
      decide_eq_true witness_237774892418767, Bool.and_true]

#print axioms terminal_fermat_checked_4013_part0

end OMA.Erdos1052Z11TerminalExclusion4009
