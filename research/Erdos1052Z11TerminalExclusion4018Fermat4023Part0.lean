import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_165030587263 : terminalFermatRowGood4018 4023 165030587263 2 := by
  decide +kernel
private theorem witness_19968701058823 : terminalFermatRowGood4018 4023 19968701058823 2 := by
  decide +kernel
private theorem witness_3804387392692183 : terminalFermatRowGood4018 4023 3804387392692183 2 := by
  decide +kernel
private theorem witness_72565291129657843 : terminalFermatRowGood4018 4023 72565291129657843 2 := by
  decide +kernel

theorem terminal_fermat_checked_4023_part0 :
    (terminalFermatRows4018 4023).all (fun row => decide (terminalFermatRowGood4018 4023 row.1 row.2)) = true := by
  change ([(165030587263,2), (19968701058823,2), (3804387392692183,2), (72565291129657843,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4023 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_165030587263,
      decide_eq_true witness_19968701058823,
      decide_eq_true witness_3804387392692183,
      decide_eq_true witness_72565291129657843, Bool.and_true]

#print axioms terminal_fermat_checked_4023_part0

end OMA.Erdos1052Z11TerminalExclusion4018
