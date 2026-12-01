import Erdos1052Z11TerminalExclusion4018Fermat
import Erdos1052Z11TerminalExclusion4018WitnessData

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem witness_599713149831883 : terminalFermatRowGood4018 4019 599713149831883 2 := by
  decide +kernel
private theorem witness_28726178854782343 : terminalFermatRowGood4018 4019 28726178854782343 2 := by
  decide +kernel
private theorem witness_292361752202227543 : terminalFermatRowGood4018 4019 292361752202227543 2 := by
  decide +kernel
private theorem witness_870315433021320703 : terminalFermatRowGood4018 4019 870315433021320703 2 := by
  decide +kernel

theorem terminal_fermat_checked_4019_part1 :
    (terminalFermatRows4018 4019 |>.drop 4 |>.take 4).all (fun row => decide (terminalFermatRowGood4018 4019 row.1 row.2)) = true := by
  change ([(599713149831883,2), (28726178854782343,2), (292361752202227543,2), (870315433021320703,2)] : List (ℕ × ℕ)).all
    (fun row => decide (terminalFermatRowGood4018 4019 row.1 row.2)) = true
  simp only [List.all_cons, List.all_nil, decide_eq_true witness_599713149831883,
      decide_eq_true witness_28726178854782343,
      decide_eq_true witness_292361752202227543,
      decide_eq_true witness_870315433021320703, Bool.and_true]

#print axioms terminal_fermat_checked_4019_part1

end OMA.Erdos1052Z11TerminalExclusion4018
