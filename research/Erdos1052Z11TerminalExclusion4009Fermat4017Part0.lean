import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4009WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11TerminalExclusion4018 (terminalFermatRowGood4018)

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_27437936767 : terminalFermatRowGood4018 4017 27437936767 2 := by
  decide +kernel
private theorem witness_259845521287 : terminalFermatRowGood4018 4017 259845521287 2 := by
  decide +kernel
private theorem witness_1965081755647 : terminalFermatRowGood4018 4017 1965081755647 2 := by
  decide +kernel
private theorem witness_31441308075727 : terminalFermatRowGood4018 4017 31441308075727 2 := by
  decide +kernel

theorem terminal_fermat_checked_4017_part0 :
    (terminalFermatRows4009 4017 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4017 row.1 row.2)) = true := by
  change ([(27437936767,2), (259845521287,2), (1965081755647,2), (31441308075727,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4017 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_27437936767,
      decide_eq_true witness_259845521287,
      decide_eq_true witness_1965081755647,
      decide_eq_true witness_31441308075727, Bool.and_true]

#print axioms terminal_fermat_checked_4017_part0

end OMA.Erdos1052Z11TerminalExclusion4009
