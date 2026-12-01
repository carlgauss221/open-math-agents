import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4009WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11TerminalExclusion4018 (terminalFermatRowGood4018)

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_2615523816766157 : terminalFermatRowGood4018 4010 2615523816766157 2 := by
  decide +kernel
private theorem witness_6596844648150713 : terminalFermatRowGood4018 4010 6596844648150713 2 := by
  decide +kernel
private theorem witness_41848261319614013 : terminalFermatRowGood4018 4010 41848261319614013 2 := by
  decide +kernel
private theorem witness_316478381828704997 : terminalFermatRowGood4018 4010 316478381828704997 2 := by
  decide +kernel

theorem terminal_fermat_checked_4010_part2 :
    (terminalFermatRows4009 4010 |>.drop 4 |>.drop 4).all (fun row => decide (terminalFermatRowGood4018 4010 row.1 row.2)) = true := by
  change ([(2615523816766157,2), (6596844648150713,2), (41848261319614013,2), (316478381828704997,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4010 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_2615523816766157,
      decide_eq_true witness_6596844648150713,
      decide_eq_true witness_41848261319614013,
      decide_eq_true witness_316478381828704997, Bool.and_true]

#print axioms terminal_fermat_checked_4010_part2

end OMA.Erdos1052Z11TerminalExclusion4009
