import Erdos1052Z11Weight4048And4049ChecksSoundness
import Erdos1052Z11Weight4048And4049ChecksCore4048
import Erdos1052Z11Weight4048And4049ChecksCore4049
import Erdos1052Z11Weight4048And4049ChecksExterior4048
import Erdos1052Z11Weight4048And4049ChecksExterior4049
import Erdos1052Z11Weight4048And4049ChecksFermat

namespace OMA.Erdos1052Z11Weight4048And4049Checks

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private theorem core_checked {w : ℕ} (hw : w = 4048 ∨ w = 4049) :
    weight4048And4049CoreCheck w 0 23 = true := by
  rcases hw with rfl | rfl
  · exact weight_4048_core_checked
  · exact weight_4049_core_checked

private theorem exterior_checked {w : ℕ} (hw : w = 4048 ∨ w = 4049) :
    weight4048And4049ExteriorCheck w 0 20 = true := by
  rcases hw with rfl | rfl
  · exact weight_4048_exterior_checked
  · exact weight_4049_exterior_checked

/-- The core-supported odd-part forms cannot yield a terminal supplier. -/
theorem no_terminal_of_weight_4048_4049_core_at_2362 {w j A r y : ℕ}
    (hw : w = 4048 ∨ w = 4049) (hj : j ≤ 22) (hA : A ∈ farTwoFreeMultiplierList)
    (hQ : 11 ^ j * A ≤ oddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * A)) (hrMod : r % 3 = 1)
    (hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) :
    False :=
  no_terminal_of_weight_4048_4049_core_checked (core_checked hw)
    (weight_4048_4049_fermat_rows_checked hw) hw hj hA hQ hr hrMod hrPrime hy hDvd hSeed

/-- The five affine successor forms cannot yield a terminal supplier. -/
theorem no_terminal_of_weight_4048_4049_exterior_at_2362 {w a j A c d p q r y : ℕ}
    (hw : w = 4048 ∨ w = 4049)
    (hPair : (c,d) ∈ ([(1,0),(2,1),(4,3),(8,7),(8,1)] : List (ℕ × ℕ)))
    (ha : 1 ≤ a) (haHi : a ≤ 67) (hj : j ≤ 19) (hA : A ∈ farTwoFreeMultiplierList)
    (hBase : 25364273089539473407 ≤ 2 ^ a * 11 ^ j * A - 1)
    (hp : p = c * (2 ^ a * 11 ^ j * A - 1) - d)
    (hpLo : 25364273089539473407 ≤ p) (hpHi : p ≤ 241167077249648952964)
    (hq : q = if w = 4048 then 11 * p else p)
    (hQ : q ≤ oddPartLimit2362 w) (hr : r = nonseedValue2362 w q) (hrMod : r % 3 = 1)
    (_hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) :
    False :=
  no_terminal_of_weight_4048_4049_exterior_checked (exterior_checked hw)
    hw hPair ha haHi hj hA hBase hp hpLo hpHi hq hQ hr hrMod hy hDvd hSeed

#print axioms no_terminal_of_weight_4048_4049_core_at_2362
#print axioms no_terminal_of_weight_4048_4049_exterior_at_2362

end OMA.Erdos1052Z11Weight4048And4049Checks
