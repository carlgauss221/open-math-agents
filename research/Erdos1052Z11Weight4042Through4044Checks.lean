import Erdos1052Z11Weight4042Through4044ChecksSoundness
import Erdos1052Z11Weight4042Through4044ChecksCore4042
import Erdos1052Z11Weight4042Through4044ChecksCore4043
import Erdos1052Z11Weight4042Through4044ChecksCore4044
import Erdos1052Z11Weight4042Through4044ChecksExterior4042Part0
import Erdos1052Z11Weight4042Through4044ChecksExterior4042Part1
import Erdos1052Z11Weight4042Through4044ChecksExterior4042Part2
import Erdos1052Z11Weight4042Through4044ChecksExterior4043Part0
import Erdos1052Z11Weight4042Through4044ChecksExterior4043Part1
import Erdos1052Z11Weight4042Through4044ChecksExterior4043Part2
import Erdos1052Z11Weight4042Through4044ChecksExterior4043Part3
import Erdos1052Z11Weight4042Through4044ChecksExterior4044Part0
import Erdos1052Z11Weight4042Through4044ChecksExterior4044Part1
import Erdos1052Z11Weight4042Through4044ChecksExterior4044Part2
import Erdos1052Z11Weight4042Through4044ChecksFermat

namespace OMA.Erdos1052Z11Weight4042Through4044Checks

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11ExteriorCatalogAt4043Data (exteriorPrimeCatalog4043)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private theorem core_checked {w : ℕ} (hw : 4042 ≤ w ∧ w ≤ 4044) :
    weight4042Through4044CoreCheck w = true := by
  rcases weight_4042_through_4044_cases hw with rfl | rfl | rfl
  · exact weight_4042_core_checked
  · exact weight_4043_core_checked
  · exact weight_4044_core_checked

private theorem exterior_checked {w : ℕ} (hw : 4042 ≤ w ∧ w ≤ 4044) :
    weight4042Through4044ExteriorCheck w exteriorPrimeCatalog4043 = true := by
  rcases weight_4042_through_4044_cases hw with rfl | rfl | rfl
  · exact (weight_4042_4044_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4043))
      weight_4042_exterior_part0_checked
      (weight_4042_4044_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4043 |>.drop 504))
      weight_4042_exterior_part1_checked
      weight_4042_exterior_part2_checked))
  · exact (weight_4042_4044_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4043))
      weight_4043_exterior_part0_checked
      (weight_4042_4044_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4043 |>.drop 504))
      weight_4043_exterior_part1_checked
      (weight_4042_4044_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4043 |>.drop 504 |>.drop 504))
      weight_4043_exterior_part2_checked
      weight_4043_exterior_part3_checked)))
  · exact (weight_4042_4044_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4043))
      weight_4044_exterior_part0_checked
      (weight_4042_4044_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4043 |>.drop 504))
      weight_4044_exterior_part1_checked
      weight_4044_exterior_part2_checked))

/-- Exclude core-supported odd parts in this valuation range. -/
theorem no_terminal_of_weight_4042_4044_core_at_2362 {w j A r y : ℕ}
    (hw : 4042 ≤ w ∧ w ≤ 4044) (hj : j ≤ 23) (hA : A ∈ farTwoFreeMultiplierList)
    (hQ : 11 ^ j * A ≤ oddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * A)) (hrMod : r % 3 = 1)
    (hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) :
    False :=
  no_terminal_of_weight_4042_4044_core_checked (core_checked hw)
    (weight_4042_4044_fermat_rows_checked hw) hw hj hA hQ hr hrMod hrPrime hy hDvd hSeed

/-- Each exterior odd part satisfying the valuation and congruence bounds has
a complementary factor that cannot divide the normalized eleven seed. -/
theorem no_terminal_of_weight_4042_4044_exterior_at_2362 {w j d r y : ℕ}
    (hw : 4042 ≤ w ∧ w ≤ 4044) (hj : j ≤ 4) (hd : d ∈ exteriorPrimeCatalog4043)
    (hQ : 11 ^ j * d ≤ oddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * d)) (hrMod : r % 3 = 1)
    (_hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) :
    False :=
  no_terminal_of_weight_4042_4044_exterior_checked (exterior_checked hw)
    hw hj hd hQ hr hrMod hy hDvd hSeed

#print axioms no_terminal_of_weight_4042_4044_core_at_2362
#print axioms no_terminal_of_weight_4042_4044_exterior_at_2362

end OMA.Erdos1052Z11Weight4042Through4044Checks
