import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_1 : terminalFermatRowGood4018 4027 1 3 := by
  decide +kernel
private theorem witness_121 : terminalFermatRowGood4018 4027 121 2 := by
  decide +kernel
private theorem witness_3429742051 : terminalFermatRowGood4018 4027 3429742051 2 := by
  decide +kernel
private theorem witness_599713149831883 : terminalFermatRowGood4018 4027 599713149831883 2 := by
  decide +kernel

theorem terminal_fermat_checked_4027_part0 :
    (terminalFermatRows4018 4027).all (fun row => decide (terminalFermatRowGood4018 4027 row.1 row.2)) = true := by
  change ([(1,3), (121,2), (3429742051,2), (599713149831883,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4027 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_1,
      decide_eq_true witness_121,
      decide_eq_true witness_3429742051,
      decide_eq_true witness_599713149831883, Bool.and_true]

#print axioms terminal_fermat_checked_4027_part0

end OMA.Erdos1052Z11TerminalExclusion4018
