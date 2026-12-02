import Erdos1052Z11TerminalWindow2974Data

namespace OMA.Erdos1052Z11TerminalWindow2974

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11OddPartBounds2974 (oddPartLimit2974)
open OMA.Erdos1052Z11SingleNonseedWeightCut2974AtTwenty (elevenSeed2974)

/-- The high terminal weights at eleven exponent 2974 leave a single
successor shape after the divisor, congruence, and complement checks. -/
theorem terminal_window_2974 {w j A r y d : ℕ}
    (hLo : 5110 ≤ w) (hHi : w ≤ 5142)
    (hj : j ≤ 18) (hA : A ∈ farTwoFreeMultiplierList)
    (hQBound : 11 ^ j * A ≤ oddPartLimit2974 w)
    (hrEq : r = 2 ^ w * (11 ^ j * A) - 1)
    (hrPrime : r.Prime) (hrMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2974 = y * d) (hdMod : d % 17844 = 1) :
    w = 5111 ∧ 11 ^ j * A = 14641 := by
  obtain ⟨cap, witnesses, hCap, hChecked⟩ := terminal_window_2974_checked hLo hHi
  exact terminal_window_2974_of_checked_row hChecked hj hA (hCap ▸ hQBound)
    hrEq hrPrime hrMod hOrder hLink hProduct hdMod

#print axioms terminal_window_2974

end OMA.Erdos1052Z11TerminalWindow2974
