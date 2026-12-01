import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_3484616679797 : terminalFermatRowGood4018 4024 3484616679797 2 := by
  decide +kernel
private theorem witness_421638618255437 : terminalFermatRowGood4018 4024 421638618255437 2 := by
  decide +kernel
private theorem witness_2615523816766157 : terminalFermatRowGood4018 4024 2615523816766157 2 := by
  decide +kernel
private theorem witness_2766835108202957 : terminalFermatRowGood4018 4024 2766835108202957 2 := by
  decide +kernel

theorem terminal_fermat_checked_4024_part0 :
    (terminalFermatRows4018 4024 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4024 row.1 row.2)) = true := by
  change ([(3484616679797,2), (421638618255437,2), (2615523816766157,2), (2766835108202957,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4024 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_3484616679797,
      decide_eq_true witness_421638618255437,
      decide_eq_true witness_2615523816766157,
      decide_eq_true witness_2766835108202957, Bool.and_true]

#print axioms terminal_fermat_checked_4024_part0

end OMA.Erdos1052Z11TerminalExclusion4018
