import Erdos1052Z11Weight4040And4041ChecksSoundness
import Erdos1052Z11Weight4040And4041ChecksCore4040
import Erdos1052Z11Weight4040And4041ChecksExterior4040Part0
import Erdos1052Z11Weight4040And4041ChecksExterior4040Part1
import Erdos1052Z11Weight4040And4041ChecksExterior4040Part2
import Erdos1052Z11Weight4040And4041ChecksExterior4040Part3
import Erdos1052Z11Weight4040And4041ChecksExterior4040Part4
import Erdos1052Z11Weight4040And4041ChecksExterior4040Part5
import Erdos1052Z11Weight4040And4041ChecksExterior4040Part6
import Erdos1052Z11Weight4040And4041ChecksExterior4040Part7
import Erdos1052Z11Weight4040And4041ChecksFermat4040Part0
import Erdos1052Z11Weight4040And4041ChecksFermat4040Part1
import Erdos1052Z11Weight4040And4041ChecksCore4041
import Erdos1052Z11Weight4040And4041ChecksExterior4041Part0
import Erdos1052Z11Weight4040And4041ChecksExterior4041Part1
import Erdos1052Z11Weight4040And4041ChecksExterior4041Part2
import Erdos1052Z11Weight4040And4041ChecksExterior4041Part3
import Erdos1052Z11Weight4040And4041ChecksExterior4041Part4
import Erdos1052Z11Weight4040And4041ChecksExterior4041Part5
import Erdos1052Z11Weight4040And4041ChecksExterior4041Part6
import Erdos1052Z11Weight4040And4041ChecksExterior4041Part7
import Erdos1052Z11Weight4040And4041ChecksExterior4041Part8
import Erdos1052Z11Weight4040And4041ChecksFermat4041Part0
import Erdos1052Z11Weight4040And4041ChecksFermat4041Part1

namespace OMA.Erdos1052Z11Weight4040And4041Checks

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11ExteriorCatalogAt4041Data (exteriorPrimeCatalog4041)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362 fermatRowGood2362)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private theorem core_checked {w : ℕ} (hw : 4040 ≤ w ∧ w ≤ 4041) :
    weight4040And4041CoreCheck w = true := by
  rcases weight_4040_4041_cases hw with rfl | rfl
  · exact weight_4040_core_checked
  · exact weight_4041_core_checked

private theorem exterior_checked {w : ℕ} (hw : 4040 ≤ w ∧ w ≤ 4041) :
    weight4040And4041ExteriorCheck w exteriorPrimeCatalog4041 = true := by
  rcases weight_4040_4041_cases hw with rfl | rfl
  · exact (weight_4040_4041_exterior_check_take_drop (n := 256) (catalog := (exteriorPrimeCatalog4041))
      weight_4040_exterior_part0_checked
      (weight_4040_4041_exterior_check_take_drop (n := 248) (catalog := (exteriorPrimeCatalog4041 |>.drop 256))
      weight_4040_exterior_part1_checked
      (weight_4040_4041_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4041 |>.drop 256 |>.drop 248))
      weight_4040_exterior_part2_checked
      (weight_4040_4041_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4041 |>.drop 256 |>.drop 248 |>.drop 504))
      weight_4040_exterior_part3_checked
      (weight_4040_4041_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4041 |>.drop 256 |>.drop 248 |>.drop 504 |>.drop 504))
      weight_4040_exterior_part4_checked
      (weight_4040_4041_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4041 |>.drop 256 |>.drop 248 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4040_exterior_part5_checked
      (weight_4040_4041_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4041 |>.drop 256 |>.drop 248 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4040_exterior_part6_checked
      weight_4040_exterior_part7_checked)))))))
  · exact (weight_4040_4041_exterior_check_take_drop (n := 256) (catalog := (exteriorPrimeCatalog4041))
      weight_4041_exterior_part0_checked
      (weight_4040_4041_exterior_check_take_drop (n := 248) (catalog := (exteriorPrimeCatalog4041 |>.drop 256))
      weight_4041_exterior_part1_checked
      (weight_4040_4041_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4041 |>.drop 256 |>.drop 248))
      weight_4041_exterior_part2_checked
      (weight_4040_4041_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4041 |>.drop 256 |>.drop 248 |>.drop 504))
      weight_4041_exterior_part3_checked
      (weight_4040_4041_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4041 |>.drop 256 |>.drop 248 |>.drop 504 |>.drop 504))
      weight_4041_exterior_part4_checked
      (weight_4040_4041_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4041 |>.drop 256 |>.drop 248 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4041_exterior_part5_checked
      (weight_4040_4041_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4041 |>.drop 256 |>.drop 248 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4041_exterior_part6_checked
      (weight_4040_4041_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4041 |>.drop 256 |>.drop 248 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4041_exterior_part7_checked
      weight_4041_exterior_part8_checked))))))))

private theorem fermat_checked {w : ℕ} (hw : 4040 ≤ w ∧ w ≤ 4041) :
    (weight4040And4041FermatRows w).all (fun row => decide (fermatRowGood2362 (w, row.1, row.2))) =
      true := by
  rcases weight_4040_4041_cases hw with rfl | rfl
  · rw [← List.take_append_drop 2 (weight4040And4041FermatRows 4040), List.all_append,
        weight_4040_fermat_part0_checked, weight_4040_fermat_part1_checked]
    rfl
  · rw [← List.take_append_drop 2 (weight4040And4041FermatRows 4041), List.all_append,
        weight_4041_fermat_part0_checked, weight_4041_fermat_part1_checked]
    rfl

/-- Exclude core-supported odd parts in this valuation range. -/
theorem no_terminal_of_weight_4040_4041_core_at_2362 {w j A r y : ℕ}
    (hw : 4040 ≤ w ∧ w ≤ 4041) (hj : j ≤ 24) (hA : A ∈ farTwoFreeMultiplierList)
    (hQ : 11 ^ j * A ≤ oddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * A)) (hrMod : r % 3 = 1)
    (hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) :
    False :=
  no_terminal_of_weight_4040_4041_core_checked (core_checked hw)
    (fermat_checked hw) hw hj hA hQ hr hrMod hrPrime hy hDvd hSeed

/-- Each exterior odd part satisfying the valuation and congruence bounds has
a complementary factor that cannot divide the normalized eleven seed. -/
theorem no_terminal_of_weight_4040_4041_exterior_at_2362 {w j d r y : ℕ}
    (hw : 4040 ≤ w ∧ w ≤ 4041) (hj : j ≤ 6) (hd : d ∈ exteriorPrimeCatalog4041)
    (hQ : 11 ^ j * d ≤ oddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * d)) (hrMod : r % 3 = 1)
    (_hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) :
    False :=
  no_terminal_of_weight_4040_4041_exterior_checked (exterior_checked hw)
    hw hj hd hQ hr hrMod hy hDvd hSeed

#print axioms no_terminal_of_weight_4040_4041_core_at_2362
#print axioms no_terminal_of_weight_4040_4041_exterior_at_2362

end OMA.Erdos1052Z11Weight4040And4041Checks
