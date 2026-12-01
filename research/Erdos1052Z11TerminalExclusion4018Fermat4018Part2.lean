import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_5063639619673295573 : terminalFermatRowGood4018 4018 5063639619673295573 2 := by
  decide +kernel
private theorem witness_8087152349881054241 : terminalFermatRowGood4018 4018 8087152349881054241 2 := by
  decide +kernel

theorem terminal_fermat_checked_4018_part2 :
    (terminalFermatRows4018 4018 |>.drop 4 |>.drop 4).all (fun row => decide (terminalFermatRowGood4018 4018 row.1 row.2)) = true := by
  change ([(5063639619673295573,2), (8087152349881054241,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4018 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_5063639619673295573,
      decide_eq_true witness_8087152349881054241, Bool.and_true]

#print axioms terminal_fermat_checked_4018_part2

end OMA.Erdos1052Z11TerminalExclusion4018
