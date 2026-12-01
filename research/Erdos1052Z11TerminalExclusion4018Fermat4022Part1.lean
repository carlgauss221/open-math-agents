import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_4564986669881 : terminalFermatRowGood4018 4022 4564986669881 2 := by
  decide +kernel
private theorem witness_34522712143931 : terminalFermatRowGood4018 4022 34522712143931 2 := by
  decide +kernel
private theorem witness_36519893836877 : terminalFermatRowGood4018 4022 36519893836877 2 := by
  decide +kernel
private theorem witness_219655711647053 : terminalFermatRowGood4018 4022 219655711647053 2 := by
  decide +kernel

theorem terminal_fermat_checked_4022_part1 :
    (terminalFermatRows4018 4022 |>.drop 4 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4022 row.1 row.2)) = true := by
  change ([(4564986669881,2), (34522712143931,2), (36519893836877,2), (219655711647053,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4022 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_4564986669881,
      decide_eq_true witness_34522712143931,
      decide_eq_true witness_36519893836877,
      decide_eq_true witness_219655711647053, Bool.and_true]

#print axioms terminal_fermat_checked_4022_part1

end OMA.Erdos1052Z11TerminalExclusion4018
