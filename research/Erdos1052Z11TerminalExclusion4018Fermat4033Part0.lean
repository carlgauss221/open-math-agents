import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_214358881 : terminalFermatRowGood4018 4033 214358881 2 := by
  decide +kernel
private theorem witness_2147483647 : terminalFermatRowGood4018 4033 2147483647 2 := by
  decide +kernel
private theorem witness_2618044087 : terminalFermatRowGood4018 4033 2618044087 2 := by
  decide +kernel
private theorem witness_16240345087 : terminalFermatRowGood4018 4033 16240345087 2 := by
  decide +kernel

theorem terminal_fermat_checked_4033_part0 :
    (terminalFermatRows4018 4033 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4033 row.1 row.2)) = true := by
  change ([(214358881,2), (2147483647,2), (2618044087,2), (16240345087,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4033 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_214358881,
      decide_eq_true witness_2147483647,
      decide_eq_true witness_2618044087,
      decide_eq_true witness_16240345087, Bool.and_true]

#print axioms terminal_fermat_checked_4033_part0

end OMA.Erdos1052Z11TerminalExclusion4018
