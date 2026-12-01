import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_1965081755647 : terminalFermatRowGood4018 4029 1965081755647 2 := by
  decide +kernel
private theorem witness_31441308075727 : terminalFermatRowGood4018 4029 31441308075727 2 := by
  decide +kernel
private theorem witness_38330783477767 : terminalFermatRowGood4018 4029 38330783477767 2 := by
  decide +kernel

theorem terminal_fermat_checked_4029_part1 :
    (terminalFermatRows4018 4029 |>.drop 4).all (fun row => decide (terminalFermatRowGood4018 4029 row.1 row.2)) = true := by
  change ([(1965081755647,2), (31441308075727,2), (38330783477767,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4029 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_1965081755647,
      decide_eq_true witness_31441308075727,
      decide_eq_true witness_38330783477767, Bool.and_true]

#print axioms terminal_fermat_checked_4029_part1

end OMA.Erdos1052Z11TerminalExclusion4018
