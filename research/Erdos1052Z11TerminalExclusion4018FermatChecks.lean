import Erdos1052Z11TerminalExclusion4018Fermat4018Part0
import Erdos1052Z11TerminalExclusion4018Fermat4018Part1
import Erdos1052Z11TerminalExclusion4018Fermat4018Part2
import Erdos1052Z11TerminalExclusion4018Fermat4019Part0
import Erdos1052Z11TerminalExclusion4018Fermat4019Part1
import Erdos1052Z11TerminalExclusion4018Fermat4019Part2
import Erdos1052Z11TerminalExclusion4018Fermat4020Part0
import Erdos1052Z11TerminalExclusion4018Fermat4020Part1
import Erdos1052Z11TerminalExclusion4018Fermat4020Part2
import Erdos1052Z11TerminalExclusion4018Fermat4021Part0
import Erdos1052Z11TerminalExclusion4018Fermat4021Part1
import Erdos1052Z11TerminalExclusion4018Fermat4021Part2
import Erdos1052Z11TerminalExclusion4018Fermat4022Part0
import Erdos1052Z11TerminalExclusion4018Fermat4022Part1
import Erdos1052Z11TerminalExclusion4018Fermat4022Part2
import Erdos1052Z11TerminalExclusion4018Fermat4022Part3
import Erdos1052Z11TerminalExclusion4018Fermat4023Part0
import Erdos1052Z11TerminalExclusion4018Fermat4024Part0
import Erdos1052Z11TerminalExclusion4018Fermat4024Part1
import Erdos1052Z11TerminalExclusion4018Fermat4025Part0
import Erdos1052Z11TerminalExclusion4018Fermat4025Part1
import Erdos1052Z11TerminalExclusion4018Fermat4026Part0
import Erdos1052Z11TerminalExclusion4018Fermat4026Part1
import Erdos1052Z11TerminalExclusion4018Fermat4027Part0
import Erdos1052Z11TerminalExclusion4018Fermat4028Part0
import Erdos1052Z11TerminalExclusion4018Fermat4029Part0
import Erdos1052Z11TerminalExclusion4018Fermat4029Part1
import Erdos1052Z11TerminalExclusion4018Fermat4030Part0
import Erdos1052Z11TerminalExclusion4018Fermat4030Part1
import Erdos1052Z11TerminalExclusion4018Fermat4031Part0
import Erdos1052Z11TerminalExclusion4018Fermat4031Part1
import Erdos1052Z11TerminalExclusion4018Fermat4032Part0
import Erdos1052Z11TerminalExclusion4018Fermat4033Part0
import Erdos1052Z11TerminalExclusion4018Fermat4033Part1
import Erdos1052Z11TerminalExclusion4018Fermat4034Part0
import Erdos1052Z11TerminalExclusion4018Fermat4035Part0

namespace OMA.Erdos1052Z11TerminalExclusion4018

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

private theorem terminal_fermat_take_drop_4018 {w n : ℕ} {rows : List (ℕ × ℕ)}
    (hLeft : (rows.take n).all (fun row => decide (terminalFermatRowGood4018 w row.1 row.2)) = true)
    (hRight : (rows.drop n).all (fun row => decide (terminalFermatRowGood4018 w row.1 row.2)) = true) :
    rows.all (fun row => decide (terminalFermatRowGood4018 w row.1 row.2)) = true := by
  rw [← List.take_append_drop n rows, List.all_append, hLeft, hRight]
  rfl

theorem terminal_window_fermat_checked_4018 {w : ℕ} (hw : 4018 ≤ w ∧ w ≤ 4035) :
    (terminalFermatRows4018 w).all (fun row => decide (terminalFermatRowGood4018 w row.1 row.2)) = true := by
  have hCases : w = 4018 ∨ w = 4019 ∨ w = 4020 ∨ w = 4021 ∨ w = 4022 ∨ w = 4023 ∨ w = 4024 ∨ w = 4025 ∨ w = 4026 ∨ w = 4027 ∨ w = 4028 ∨ w = 4029 ∨ w = 4030 ∨ w = 4031 ∨ w = 4032 ∨ w = 4033 ∨ w = 4034 ∨ w = 4035 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (terminal_fermat_take_drop_4018 (w := 4018) (n := 4) (rows := (terminalFermatRows4018 4018))
      terminal_fermat_checked_4018_part0
      (terminal_fermat_take_drop_4018 (w := 4018) (n := 4) (rows := (terminalFermatRows4018 4018 |>.drop 4))
        terminal_fermat_checked_4018_part1
        terminal_fermat_checked_4018_part2))
  · exact (terminal_fermat_take_drop_4018 (w := 4019) (n := 4) (rows := (terminalFermatRows4018 4019))
      terminal_fermat_checked_4019_part0
      (terminal_fermat_take_drop_4018 (w := 4019) (n := 4) (rows := (terminalFermatRows4018 4019 |>.drop 4))
        terminal_fermat_checked_4019_part1
        terminal_fermat_checked_4019_part2))
  · exact (terminal_fermat_take_drop_4018 (w := 4020) (n := 4) (rows := (terminalFermatRows4018 4020))
      terminal_fermat_checked_4020_part0
      (terminal_fermat_take_drop_4018 (w := 4020) (n := 4) (rows := (terminalFermatRows4018 4020 |>.drop 4))
        terminal_fermat_checked_4020_part1
        terminal_fermat_checked_4020_part2))
  · exact (terminal_fermat_take_drop_4018 (w := 4021) (n := 4) (rows := (terminalFermatRows4018 4021))
      terminal_fermat_checked_4021_part0
      (terminal_fermat_take_drop_4018 (w := 4021) (n := 4) (rows := (terminalFermatRows4018 4021 |>.drop 4))
        terminal_fermat_checked_4021_part1
        terminal_fermat_checked_4021_part2))
  · exact (terminal_fermat_take_drop_4018 (w := 4022) (n := 4) (rows := (terminalFermatRows4018 4022))
      terminal_fermat_checked_4022_part0
      (terminal_fermat_take_drop_4018 (w := 4022) (n := 4) (rows := (terminalFermatRows4018 4022 |>.drop 4))
        terminal_fermat_checked_4022_part1
        (terminal_fermat_take_drop_4018 (w := 4022) (n := 4) (rows := (terminalFermatRows4018 4022 |>.drop 4 |>.drop 4))
          terminal_fermat_checked_4022_part2
          terminal_fermat_checked_4022_part3)))
  · exact terminal_fermat_checked_4023_part0
  · exact (terminal_fermat_take_drop_4018 (w := 4024) (n := 4) (rows := (terminalFermatRows4018 4024))
      terminal_fermat_checked_4024_part0
      terminal_fermat_checked_4024_part1)
  · exact (terminal_fermat_take_drop_4018 (w := 4025) (n := 4) (rows := (terminalFermatRows4018 4025))
      terminal_fermat_checked_4025_part0
      terminal_fermat_checked_4025_part1)
  · exact (terminal_fermat_take_drop_4018 (w := 4026) (n := 4) (rows := (terminalFermatRows4018 4026))
      terminal_fermat_checked_4026_part0
      terminal_fermat_checked_4026_part1)
  · exact terminal_fermat_checked_4027_part0
  · exact terminal_fermat_checked_4028_part0
  · exact (terminal_fermat_take_drop_4018 (w := 4029) (n := 4) (rows := (terminalFermatRows4018 4029))
      terminal_fermat_checked_4029_part0
      terminal_fermat_checked_4029_part1)
  · exact (terminal_fermat_take_drop_4018 (w := 4030) (n := 4) (rows := (terminalFermatRows4018 4030))
      terminal_fermat_checked_4030_part0
      terminal_fermat_checked_4030_part1)
  · exact (terminal_fermat_take_drop_4018 (w := 4031) (n := 4) (rows := (terminalFermatRows4018 4031))
      terminal_fermat_checked_4031_part0
      terminal_fermat_checked_4031_part1)
  · exact terminal_fermat_checked_4032_part0
  · exact (terminal_fermat_take_drop_4018 (w := 4033) (n := 4) (rows := (terminalFermatRows4018 4033))
      terminal_fermat_checked_4033_part0
      terminal_fermat_checked_4033_part1)
  · exact terminal_fermat_checked_4034_part0
  · exact terminal_fermat_checked_4035_part0

#print axioms terminal_window_fermat_checked_4018

end OMA.Erdos1052Z11TerminalExclusion4018
