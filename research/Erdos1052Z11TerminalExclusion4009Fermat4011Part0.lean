import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4009WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11TerminalExclusion4018 (terminalFermatRowGood4018)

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_14641 : terminalFermatRowGood4018 4011 14641 2 := by
  decide +kernel
private theorem witness_214358881 : terminalFermatRowGood4018 4011 214358881 2 := by
  decide +kernel
private theorem witness_165030587263 : terminalFermatRowGood4018 4011 165030587263 2 := by
  decide +kernel
private theorem witness_237406436816383 : terminalFermatRowGood4018 4011 237406436816383 2 := by
  decide +kernel

theorem terminal_fermat_checked_4011_part0 :
    (terminalFermatRows4009 4011 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4011 row.1 row.2)) = true := by
  change ([(14641,2), (214358881,2), (165030587263,2), (237406436816383,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4011 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_14641,
      decide_eq_true witness_214358881,
      decide_eq_true witness_165030587263,
      decide_eq_true witness_237406436816383, Bool.and_true]

#print axioms terminal_fermat_checked_4011_part0

end OMA.Erdos1052Z11TerminalExclusion4009
