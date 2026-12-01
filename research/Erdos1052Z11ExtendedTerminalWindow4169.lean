import Erdos1052Z11ExtendedTerminalWindow4169Numeric4169
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4170
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4171
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4172
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4173
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4174
import Erdos1052Z11ExtendedTerminalWindow4169Numeric4175

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11ExtendedSuccessorData2446

/-- The seven additional weights are excluded by checked terminal witnesses. -/
theorem extended_terminal_window_4169_no_candidate_2446 {w j A r y d : ℕ}
    (hLo : 4169 ≤ w) (hHi : w ≤ 4175)
    (hj : j ≤ 34) (hA : A ∈ extendedTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 w)
    (hr : r = 2 ^ w * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  have hWeights : w = 4169 ∨ w = 4170 ∨ w = 4171 ∨ w = 4172 ∨
      w = 4173 ∨ w = 4174 ∨ w = 4175 := by omega
  rcases hWeights with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_extended_terminal_4169_candidate_4169 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact no_extended_terminal_4169_candidate_4170 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact no_extended_terminal_4169_candidate_4171 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact no_extended_terminal_4169_candidate_4172 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact no_extended_terminal_4169_candidate_4173 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact no_extended_terminal_4169_candidate_4174 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact no_extended_terminal_4169_candidate_4175 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod

#print axioms extended_terminal_window_4169_no_candidate_2446

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
