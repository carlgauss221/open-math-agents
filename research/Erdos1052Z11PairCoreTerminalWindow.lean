import Erdos1052Z11PairCoreTerminalWindowNumeric4164
import Erdos1052Z11PairCoreTerminalWindowNumeric4165

namespace OMA.Erdos1052Z11PairCoreTerminalWindow

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11PairCoreSuccessorData2446

/-- The two additional weights are excluded by checked terminal witnesses. -/
theorem pair_core_terminal_window_no_candidate_2446 {w j A r y d : ℕ}
    (hLo : 4164 ≤ w) (hHi : w ≤ 4165)
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 w)
    (hr : r = 2 ^ w * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  have hWeights : w = 4164 ∨ w = 4165 := by omega
  rcases hWeights with rfl | rfl
  · exact no_pair_core_terminal_candidate_4164 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod
  · exact no_pair_core_terminal_candidate_4165 hj hA hCap hr hPrime hMod hOrder hLink
      hProduct hdMod

#print axioms pair_core_terminal_window_no_candidate_2446

end OMA.Erdos1052Z11PairCoreTerminalWindow
