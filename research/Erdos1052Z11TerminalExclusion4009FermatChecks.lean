import Erdos1052Z11TerminalExclusion4009Fermat4009Part0
import Erdos1052Z11TerminalExclusion4009Fermat4009Part1
import Erdos1052Z11TerminalExclusion4009Fermat4010Part0
import Erdos1052Z11TerminalExclusion4009Fermat4010Part1
import Erdos1052Z11TerminalExclusion4009Fermat4010Part2
import Erdos1052Z11TerminalExclusion4009Fermat4011Part0
import Erdos1052Z11TerminalExclusion4009Fermat4011Part1
import Erdos1052Z11TerminalExclusion4009Fermat4012Part0
import Erdos1052Z11TerminalExclusion4009Fermat4012Part1
import Erdos1052Z11TerminalExclusion4009Fermat4013Part0
import Erdos1052Z11TerminalExclusion4009Fermat4014Part0
import Erdos1052Z11TerminalExclusion4009Fermat4014Part1
import Erdos1052Z11TerminalExclusion4009Fermat4014Part2
import Erdos1052Z11TerminalExclusion4009Fermat4015Part0
import Erdos1052Z11TerminalExclusion4009Fermat4015Part1
import Erdos1052Z11TerminalExclusion4009Fermat4016Part0
import Erdos1052Z11TerminalExclusion4009Fermat4017Part0
import Erdos1052Z11TerminalExclusion4009Fermat4017Part1

namespace OMA.Erdos1052Z11TerminalExclusion4009

open OMA.Erdos1052Z11TerminalExclusion4018 (terminalFermatRowGood4018)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

private theorem terminal_fermat_take_drop_4009 {w n : ℕ} {rows : List (ℕ × ℕ)}
    (hLeft : (rows.take n).all (fun row => decide (terminalFermatRowGood4018 w row.1 row.2)) = true)
    (hRight : (rows.drop n).all (fun row => decide (terminalFermatRowGood4018 w row.1 row.2)) = true) :
    rows.all (fun row => decide (terminalFermatRowGood4018 w row.1 row.2)) = true := by
  rw [← List.take_append_drop n rows, List.all_append, hLeft, hRight]
  rfl

theorem terminal_window_fermat_checked_4009 {w : ℕ} (hw : 4009 ≤ w ∧ w ≤ 4017) :
    (terminalFermatRows4009 w).all (fun row => decide (terminalFermatRowGood4018 w row.1 row.2)) = true := by
  have hCases : w = 4009 ∨ w = 4010 ∨ w = 4011 ∨ w = 4012 ∨ w = 4013 ∨ w = 4014 ∨ w = 4015 ∨ w = 4016 ∨ w = 4017 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (terminal_fermat_take_drop_4009 (w := 4009) (n := 4) (rows := (terminalFermatRows4009 4009))
      terminal_fermat_checked_4009_part0
      terminal_fermat_checked_4009_part1)
  · exact (terminal_fermat_take_drop_4009 (w := 4010) (n := 4) (rows := (terminalFermatRows4009 4010))
      terminal_fermat_checked_4010_part0
      (terminal_fermat_take_drop_4009 (w := 4010) (n := 4) (rows := (terminalFermatRows4009 4010 |>.drop 4))
        terminal_fermat_checked_4010_part1
        terminal_fermat_checked_4010_part2))
  · exact (terminal_fermat_take_drop_4009 (w := 4011) (n := 4) (rows := (terminalFermatRows4009 4011))
      terminal_fermat_checked_4011_part0
      terminal_fermat_checked_4011_part1)
  · exact (terminal_fermat_take_drop_4009 (w := 4012) (n := 4) (rows := (terminalFermatRows4009 4012))
      terminal_fermat_checked_4012_part0
      terminal_fermat_checked_4012_part1)
  · exact terminal_fermat_checked_4013_part0
  · exact (terminal_fermat_take_drop_4009 (w := 4014) (n := 4) (rows := (terminalFermatRows4009 4014))
      terminal_fermat_checked_4014_part0
      (terminal_fermat_take_drop_4009 (w := 4014) (n := 4) (rows := (terminalFermatRows4009 4014 |>.drop 4))
        terminal_fermat_checked_4014_part1
        terminal_fermat_checked_4014_part2))
  · exact (terminal_fermat_take_drop_4009 (w := 4015) (n := 4) (rows := (terminalFermatRows4009 4015))
      terminal_fermat_checked_4015_part0
      terminal_fermat_checked_4015_part1)
  · exact terminal_fermat_checked_4016_part0
  · exact (terminal_fermat_take_drop_4009 (w := 4017) (n := 4) (rows := (terminalFermatRows4009 4017))
      terminal_fermat_checked_4017_part0
      terminal_fermat_checked_4017_part1)

#print axioms terminal_window_fermat_checked_4009

end OMA.Erdos1052Z11TerminalExclusion4009
