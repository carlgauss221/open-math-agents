import Erdos1052Z11TerminalWindowNumeric4185
import Erdos1052Z11TerminalWindowNumeric4186
import Erdos1052Z11TerminalWindowNumeric4187
import Erdos1052Z11TerminalWindowNumeric4188
import Erdos1052Z11TerminalWindowNumeric4189
import Erdos1052Z11TerminalWindowNumeric4190
import Erdos1052Z11TerminalWindowNumeric4191
import Erdos1052Z11TerminalWindowNumeric4192
import Erdos1052Z11TerminalWindowNumeric4193
import Erdos1052Z11TerminalWindowNumeric4194
import Erdos1052Z11TerminalWindowNumeric4195

namespace OMA.Erdos1052Z11TerminalWindow

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)

/-- Every admissible odd part in this valuation window either gives a
composite candidate or forces a complement too large for the seed. -/
theorem terminal_window_no_candidate_2446 {w j A r y d : ℕ}
    (hLo : 4185 ≤ w) (hHi : w ≤ 4195)
    (hj : j ≤ 25) (hA : A ∈ terminalMultiplierBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 w)
    (hr : r = 2 ^ w * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  have hCases : w = 4185 ∨ w = 4186 ∨ w = 4187 ∨ w = 4188 ∨ w = 4189 ∨ w = 4190 ∨
      w = 4191 ∨ w = 4192 ∨ w = 4193 ∨ w = 4194 ∨ w = 4195 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_terminal_candidate_4185 hj hA hCap hr hPrime hMod hOrder hLink hProduct hdMod
  · exact no_terminal_candidate_4186 hj hA hCap hr hPrime hMod hOrder hLink hProduct hdMod
  · exact no_terminal_candidate_4187 hj hA hCap hr hPrime hMod hOrder hLink hProduct hdMod
  · exact no_terminal_candidate_4188 hj hA hCap hr hPrime hMod hOrder hLink hProduct hdMod
  · exact no_terminal_candidate_4189 hj hA hCap hr hPrime hMod hOrder hLink hProduct hdMod
  · exact no_terminal_candidate_4190 hj hA hCap hr hPrime hMod hOrder hLink hProduct hdMod
  · exact no_terminal_candidate_4191 hj hA hCap hr hPrime hMod hOrder hLink hProduct hdMod
  · exact no_terminal_candidate_4192 hj hA hCap hr hPrime hMod hOrder hLink hProduct hdMod
  · exact no_terminal_candidate_4193 hj hA hCap hr hPrime hMod hOrder hLink hProduct hdMod
  · exact no_terminal_candidate_4194 hj hA hCap hr hPrime hMod hOrder hLink hProduct hdMod
  · exact no_terminal_candidate_4195 hj hA hCap hr hPrime hMod hOrder hLink hProduct hdMod

#print axioms terminal_window_no_candidate_2446

end OMA.Erdos1052Z11TerminalWindow
