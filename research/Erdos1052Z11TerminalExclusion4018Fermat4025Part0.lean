import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_14641 : terminalFermatRowGood4018 4025 14641 2 := by
  decide +kernel
private theorem witness_3138428376721 : terminalFermatRowGood4018 4025 3138428376721 2 := by
  decide +kernel
private theorem witness_31441308075727 : terminalFermatRowGood4018 4025 31441308075727 2 := by
  decide +kernel
private theorem witness_401718832205647 : terminalFermatRowGood4018 4025 401718832205647 2 := by
  decide +kernel

theorem terminal_fermat_checked_4025_part0 :
    (terminalFermatRows4018 4025 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4025 row.1 row.2)) = true := by
  change ([(14641,2), (3138428376721,2), (31441308075727,2), (401718832205647,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4025 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_14641,
      decide_eq_true witness_3138428376721,
      decide_eq_true witness_31441308075727,
      decide_eq_true witness_401718832205647, Bool.and_true]

#print axioms terminal_fermat_checked_4025_part0

end OMA.Erdos1052Z11TerminalExclusion4018
