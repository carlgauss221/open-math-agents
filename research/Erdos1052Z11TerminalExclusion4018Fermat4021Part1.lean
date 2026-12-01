import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_3319990348807 : terminalFermatRowGood4018 4021 3319990348807 2 := by
  decide +kernel
private theorem witness_379749833583241 : terminalFermatRowGood4018 4021 379749833583241 2 := by
  decide +kernel
private theorem witness_401718832205647 : terminalFermatRowGood4018 4021 401718832205647 2 := by
  decide +kernel
private theorem witness_28770761982670807 : terminalFermatRowGood4018 4021 28770761982670807 2 := by
  decide +kernel

theorem terminal_fermat_checked_4021_part1 :
    (terminalFermatRows4018 4021 |>.drop 4 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4021 row.1 row.2)) = true := by
  change ([(3319990348807,2), (379749833583241,2), (401718832205647,2), (28770761982670807,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4021 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_3319990348807,
      decide_eq_true witness_379749833583241,
      decide_eq_true witness_401718832205647,
      decide_eq_true witness_28770761982670807, Bool.and_true]

#print axioms terminal_fermat_checked_4021_part1

end OMA.Erdos1052Z11TerminalExclusion4018
