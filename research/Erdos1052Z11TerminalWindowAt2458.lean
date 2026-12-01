import Erdos1052Z11OddPartLimit4186At2458
import Erdos1052Z11TerminalWindow2458LowerChecks
import Erdos1052Z11TerminalWindow2458UpperChecks

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2458 oddPartLimit2458)
open OMA.Erdos1052Z11PairCoreSuccessorData2446 (pairCoreTerminalBases2446)

/-- The high terminal weights at eleven exponent 2458 leave a single
successor shape after the divisor, congruence, and complement checks. -/
theorem terminal_window_2458_exception {w j A r y d : ℕ}
    (hLo : 4186 ≤ w) (hHi : w ≤ 4216)
    (hj : j ≤ 37) (hA : A ∈ pairCoreTerminalBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2458 w)
    (hr : r = 2 ^ w * (11 ^ j * A) - 1)
    (hPrime : r.Prime) (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    w = 4198 ∧ 11 ^ j * A = 1331 := by
  by_cases hLow : w ≤ 4189
  · interval_cases w
    · exact terminal_candidate_2458_at_4186 hj hA hCap hr hPrime hMod hOrder hLink hProduct hdMod
    · exact terminal_candidate_2458_at_4187 hj hA hCap hr hPrime hMod hOrder hLink hProduct hdMod
    · exact terminal_candidate_2458_at_4188 hj hA hCap hr hPrime hMod hOrder hLink hProduct hdMod
    · exact terminal_candidate_2458_at_4189 hj hA hCap hr hPrime hMod hOrder hLink hProduct hdMod
  · exact terminal_candidate_2458_upper (by omega) hHi hj hA hCap hr hPrime hMod
      hOrder hLink hProduct hdMod

#print axioms terminal_window_2458_exception

end OMA.Erdos1052Z11TerminalWindowAt2458
