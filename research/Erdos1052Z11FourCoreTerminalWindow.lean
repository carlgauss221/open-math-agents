import Erdos1052Z11FourCoreTerminalWindowNumeric4166
import Erdos1052Z11FourCoreTerminalWindowNumeric4167
import Erdos1052Z11FourCoreTerminalWindowNumeric4168

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11FourCoreSuccessorData2446

/-- The three additional weights are excluded by checked terminal witnesses. -/
theorem four_core_terminal_window_no_candidate_2446 {w j A r y d : ℕ}
    (hLo : 4166 ≤ w) (hHi : w ≤ 4168)
    (hj : j ≤ 35) (hA : A ∈ fourCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 w)
    (hr : r = 2 ^ w * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  have hWeights : w = 4166 ∨ w = 4167 ∨ w = 4168 := by omega
  rcases hWeights with rfl | rfl | rfl
  · exact no_four_core_terminal_candidate_4166 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact no_four_core_terminal_candidate_4167 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact no_four_core_terminal_candidate_4168 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod

#print axioms four_core_terminal_window_no_candidate_2446

end OMA.Erdos1052Z11FourCoreTerminalWindow
