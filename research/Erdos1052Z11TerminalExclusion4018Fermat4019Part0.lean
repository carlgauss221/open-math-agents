import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_1771561 : terminalFermatRowGood4018 4019 1771561 2 := by
  decide +kernel
private theorem witness_3429742051 : terminalFermatRowGood4018 4019 3429742051 2 := by
  decide +kernel
private theorem witness_3138428376721 : terminalFermatRowGood4018 4019 3138428376721 2 := by
  decide +kernel
private theorem witness_19968701058823 : terminalFermatRowGood4018 4019 19968701058823 2 := by
  decide +kernel

theorem terminal_fermat_checked_4019_part0 :
    (terminalFermatRows4018 4019 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4019 row.1 row.2)) = true := by
  change ([(1771561,2), (3429742051,2), (3138428376721,2), (19968701058823,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4019 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_1771561,
      decide_eq_true witness_3429742051,
      decide_eq_true witness_3138428376721,
      decide_eq_true witness_19968701058823, Bool.and_true]

#print axioms terminal_fermat_checked_4019_part0

end OMA.Erdos1052Z11TerminalExclusion4018
