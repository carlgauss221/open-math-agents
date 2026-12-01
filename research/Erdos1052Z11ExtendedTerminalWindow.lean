import Erdos1052Z11ExtendedTerminalWindowNumeric4181First
import Erdos1052Z11ExtendedTerminalWindowNumeric4181Second
import Erdos1052Z11ExtendedTerminalWindowNumeric4181Third
import Erdos1052Z11ExtendedTerminalWindowNumeric4182First
import Erdos1052Z11ExtendedTerminalWindowNumeric4182Second
import Erdos1052Z11ExtendedTerminalWindowNumeric4182Third
import Erdos1052Z11ExtendedTerminalWindowNumeric4183First
import Erdos1052Z11ExtendedTerminalWindowNumeric4183Second
import Erdos1052Z11ExtendedTerminalWindowNumeric4183Third
import Erdos1052Z11ExtendedTerminalWindowNumeric4184First
import Erdos1052Z11ExtendedTerminalWindowNumeric4184Second
import Erdos1052Z11ExtendedTerminalWindowNumeric4184Third

namespace OMA.Erdos1052Z11ExtendedTerminalWindow

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)

/-- The next four weights are excluded by the checked complement and compositeness witnesses. -/
theorem extended_terminal_window_no_candidate_2446 {w j A r y d : ℕ}
    (hLo : 4181 ≤ w) (hHi : w ≤ 4184)
    (hj : j ≤ 27) (hA : A ∈ extendedTerminalMultiplierBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 w)
    (hr : r = 2 ^ w * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  have hWeights : w = 4181 ∨ w = 4182 ∨ w = 4183 ∨ w = 4184 := by omega
  have hBases := extended_computed_base_mem_cases_2446 hA
  rcases hWeights with rfl | rfl | rfl | rfl
  · rcases hBases with hBase | hBase | hBase
    · exact no_extended_terminal_candidate_4181_first hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_extended_terminal_candidate_4181_second hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_extended_terminal_candidate_4181_third hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
  · rcases hBases with hBase | hBase | hBase
    · exact no_extended_terminal_candidate_4182_first hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_extended_terminal_candidate_4182_second hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_extended_terminal_candidate_4182_third hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
  · rcases hBases with hBase | hBase | hBase
    · exact no_extended_terminal_candidate_4183_first hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_extended_terminal_candidate_4183_second hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_extended_terminal_candidate_4183_third hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
  · rcases hBases with hBase | hBase | hBase
    · exact no_extended_terminal_candidate_4184_first hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_extended_terminal_candidate_4184_second hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod
    · exact no_extended_terminal_candidate_4184_third hj hBase hCap hr hPrime hMod hOrder hLink
        hProduct hdMod

#print axioms extended_terminal_window_no_candidate_2446

end OMA.Erdos1052Z11ExtendedTerminalWindow
