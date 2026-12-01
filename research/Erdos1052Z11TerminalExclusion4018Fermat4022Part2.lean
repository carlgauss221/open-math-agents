import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_4177248169415651 : terminalFermatRowGood4018 4022 4177248169415651 2 := by
  decide +kernel
private theorem witness_6596844648150713 : terminalFermatRowGood4018 4022 6596844648150713 2 := by
  decide +kernel
private theorem witness_41848261319614013 : terminalFermatRowGood4018 4022 41848261319614013 2 := by
  decide +kernel
private theorem witness_51018272808907877 : terminalFermatRowGood4018 4022 51018272808907877 2 := by
  decide +kernel

theorem terminal_fermat_checked_4022_part2 :
    (terminalFermatRows4018 4022 |>.drop 4 |>.drop 4 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4022 row.1 row.2)) = true := by
  change ([(4177248169415651,2), (6596844648150713,2), (41848261319614013,2), (51018272808907877,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4022 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_4177248169415651,
      decide_eq_true witness_6596844648150713,
      decide_eq_true witness_41848261319614013,
      decide_eq_true witness_51018272808907877, Bool.and_true]

#print axioms terminal_fermat_checked_4022_part2

end OMA.Erdos1052Z11TerminalExclusion4018
