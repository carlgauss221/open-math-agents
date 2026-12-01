import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4009WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11TerminalExclusion4018 (terminalFermatRowGood4018)

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_907039141 : terminalFermatRowGood4018 4015 907039141 2 := by
  decide +kernel
private theorem witness_165030587263 : terminalFermatRowGood4018 4015 165030587263 2 := by
  decide +kernel
private theorem witness_19968701058823 : terminalFermatRowGood4018 4015 19968701058823 2 := by
  decide +kernel
private theorem witness_1606875167669101 : terminalFermatRowGood4018 4015 1606875167669101 2 := by
  decide +kernel

theorem terminal_fermat_checked_4015_part0 :
    (terminalFermatRows4009 4015 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4015 row.1 row.2)) = true := by
  change ([(907039141,2), (165030587263,2), (19968701058823,2), (1606875167669101,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4015 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_907039141,
      decide_eq_true witness_165030587263,
      decide_eq_true witness_19968701058823,
      decide_eq_true witness_1606875167669101, Bool.and_true]

#print axioms terminal_fermat_checked_4015_part0

end OMA.Erdos1052Z11TerminalExclusion4009
