import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_1 : terminalFermatRowGood4018 4021 1 3 := by
  decide +kernel
private theorem witness_16240345087 : terminalFermatRowGood4018 4021 16240345087 2 := by
  decide +kernel
private theorem witness_259845521287 : terminalFermatRowGood4018 4021 259845521287 2 := by
  decide +kernel
private theorem witness_316783334527 : terminalFermatRowGood4018 4021 316783334527 2 := by
  decide +kernel

theorem terminal_fermat_checked_4021_part0 :
    (terminalFermatRows4018 4021 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4021 row.1 row.2)) = true := by
  change ([(1,3), (16240345087,2), (259845521287,2), (316783334527,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4021 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_1,
      decide_eq_true witness_16240345087,
      decide_eq_true witness_259845521287,
      decide_eq_true witness_316783334527, Bool.and_true]

#print axioms terminal_fermat_checked_4021_part0

end OMA.Erdos1052Z11TerminalExclusion4018
