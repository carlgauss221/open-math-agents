import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_19487171 : terminalFermatRowGood4018 4026 19487171 2 := by
  decide +kernel
private theorem witness_9977430551 : terminalFermatRowGood4018 4026 9977430551 2 := by
  decide +kernel
private theorem witness_219655711647053 : terminalFermatRowGood4018 4026 219655711647053 2 := by
  decide +kernel
private theorem witness_345853399335653 : terminalFermatRowGood4018 4026 345853399335653 2 := by
  decide +kernel

theorem terminal_fermat_checked_4026_part0 :
    (terminalFermatRows4018 4026 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4026 row.1 row.2)) = true := by
  change ([(19487171,2), (9977430551,2), (219655711647053,2), (345853399335653,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4026 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_19487171,
      decide_eq_true witness_9977430551,
      decide_eq_true witness_219655711647053,
      decide_eq_true witness_345853399335653, Bool.and_true]

#print axioms terminal_fermat_checked_4026_part0

end OMA.Erdos1052Z11TerminalExclusion4018
