import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_345854388832997 : terminalFermatRowGood4018 4026 345854388832997 2 := by
  decide +kernel
private theorem witness_26578341109293413 : terminalFermatRowGood4018 4026 26578341109293413 2 := by
  decide +kernel
private theorem witness_41848381048792637 : terminalFermatRowGood4018 4026 41848381048792637 2 := by
  decide +kernel
private theorem witness_51018272808907877 : terminalFermatRowGood4018 4026 51018272808907877 2 := by
  decide +kernel

theorem terminal_fermat_checked_4026_part1 :
    (terminalFermatRows4018 4026 |>.drop 4).all (fun row => decide (terminalFermatRowGood4018 4026 row.1 row.2)) = true := by
  change ([(345854388832997,2), (26578341109293413,2), (41848381048792637,2), (51018272808907877,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4026 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_345854388832997,
      decide_eq_true witness_26578341109293413,
      decide_eq_true witness_41848381048792637,
      decide_eq_true witness_51018272808907877, Bool.and_true]

#print axioms terminal_fermat_checked_4026_part1

end OMA.Erdos1052Z11TerminalExclusion4018
