import Erdos1052Z11Weight4038And4039ChecksSoundness
import Erdos1052Z11Weight4038And4039ChecksCore4038
import Erdos1052Z11Weight4038And4039ChecksExterior4038Part0
import Erdos1052Z11Weight4038And4039ChecksExterior4038Part1
import Erdos1052Z11Weight4038And4039ChecksExterior4038Part2
import Erdos1052Z11Weight4038And4039ChecksExterior4038Part3
import Erdos1052Z11Weight4038And4039ChecksExterior4038Part4
import Erdos1052Z11Weight4038And4039ChecksExterior4038Part5
import Erdos1052Z11Weight4038And4039ChecksExterior4038Part6
import Erdos1052Z11Weight4038And4039ChecksExterior4038Part7
import Erdos1052Z11Weight4038And4039ChecksFermat4038Part0
import Erdos1052Z11Weight4038And4039ChecksFermat4038Part1
import Erdos1052Z11Weight4038And4039ChecksCore4039
import Erdos1052Z11Weight4038And4039ChecksExterior4039Part0
import Erdos1052Z11Weight4038And4039ChecksExterior4039Part1
import Erdos1052Z11Weight4038And4039ChecksExterior4039Part2
import Erdos1052Z11Weight4038And4039ChecksExterior4039Part3
import Erdos1052Z11Weight4038And4039ChecksExterior4039Part4
import Erdos1052Z11Weight4038And4039ChecksExterior4039Part5
import Erdos1052Z11Weight4038And4039ChecksExterior4039Part6
import Erdos1052Z11Weight4038And4039ChecksExterior4039Part7
import Erdos1052Z11Weight4038And4039ChecksExterior4039Part8
import Erdos1052Z11Weight4038And4039ChecksExterior4039Part9
import Erdos1052Z11Weight4038And4039ChecksFermat4039Part0
import Erdos1052Z11Weight4038And4039ChecksFermat4039Part1

namespace OMA.Erdos1052Z11Weight4038And4039Checks

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11ExteriorCatalogAt4039Data (exteriorPrimeCatalog4039)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362 fermatRowGood2362)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private theorem core_checked {w : ℕ} (hw : 4038 ≤ w ∧ w ≤ 4039) :
    weight4038And4039CoreCheck w = true := by
  rcases weight_4038_4039_cases hw with rfl | rfl
  · exact weight_4038_core_checked
  · exact weight_4039_core_checked

private theorem exterior_checked {w : ℕ} (hw : 4038 ≤ w ∧ w ≤ 4039) :
    weight4038And4039ExteriorCheck w exteriorPrimeCatalog4039 = true := by
  rcases weight_4038_4039_cases hw with rfl | rfl
  · exact (weight_4038_4039_exterior_check_take_drop (n := 256) (catalog := (exteriorPrimeCatalog4039))
      weight_4038_exterior_part0_checked
      (weight_4038_4039_exterior_check_take_drop (n := 248) (catalog := (exteriorPrimeCatalog4039 |>.drop 256))
      weight_4038_exterior_part1_checked
      (weight_4038_4039_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4039 |>.drop 256 |>.drop 248))
      weight_4038_exterior_part2_checked
      (weight_4038_4039_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4039 |>.drop 256 |>.drop 248 |>.drop 504))
      weight_4038_exterior_part3_checked
      (weight_4038_4039_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4039 |>.drop 256 |>.drop 248 |>.drop 504 |>.drop 504))
      weight_4038_exterior_part4_checked
      (weight_4038_4039_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4039 |>.drop 256 |>.drop 248 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4038_exterior_part5_checked
      (weight_4038_4039_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4039 |>.drop 256 |>.drop 248 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4038_exterior_part6_checked
      weight_4038_exterior_part7_checked)))))))
  · exact (weight_4038_4039_exterior_check_take_drop (n := 256) (catalog := (exteriorPrimeCatalog4039))
      weight_4039_exterior_part0_checked
      (weight_4038_4039_exterior_check_take_drop (n := 248) (catalog := (exteriorPrimeCatalog4039 |>.drop 256))
      weight_4039_exterior_part1_checked
      (weight_4038_4039_exterior_check_take_drop (n := 252) (catalog := (exteriorPrimeCatalog4039 |>.drop 256 |>.drop 248))
      weight_4039_exterior_part2_checked
      (weight_4038_4039_exterior_check_take_drop (n := 252) (catalog := (exteriorPrimeCatalog4039 |>.drop 256 |>.drop 248 |>.drop 252))
      weight_4039_exterior_part3_checked
      (weight_4038_4039_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4039 |>.drop 256 |>.drop 248 |>.drop 252 |>.drop 252))
      weight_4039_exterior_part4_checked
      (weight_4038_4039_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4039 |>.drop 256 |>.drop 248 |>.drop 252 |>.drop 252 |>.drop 504))
      weight_4039_exterior_part5_checked
      (weight_4038_4039_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4039 |>.drop 256 |>.drop 248 |>.drop 252 |>.drop 252 |>.drop 504 |>.drop 504))
      weight_4039_exterior_part6_checked
      (weight_4038_4039_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4039 |>.drop 256 |>.drop 248 |>.drop 252 |>.drop 252 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4039_exterior_part7_checked
      (weight_4038_4039_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4039 |>.drop 256 |>.drop 248 |>.drop 252 |>.drop 252 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4039_exterior_part8_checked
      weight_4039_exterior_part9_checked)))))))))

private theorem fermat_checked {w : ℕ} (hw : 4038 ≤ w ∧ w ≤ 4039) :
    (weight4038And4039FermatRows w).all (fun row => decide (fermatRowGood2362 (w, row.1, row.2))) =
      true := by
  rcases weight_4038_4039_cases hw with rfl | rfl
  · rw [← List.take_append_drop 2 (weight4038And4039FermatRows 4038), List.all_append,
        weight_4038_fermat_part0_checked, weight_4038_fermat_part1_checked]
    rfl
  · rw [← List.take_append_drop 2 (weight4038And4039FermatRows 4039), List.all_append,
        weight_4039_fermat_part0_checked, weight_4039_fermat_part1_checked]
    rfl

/-- Exclude core-supported odd parts in this valuation range. -/
theorem no_terminal_of_weight_4038_4039_core_at_2362 {w j A r y : ℕ}
    (hw : 4038 ≤ w ∧ w ≤ 4039) (hj : j ≤ 25) (hA : A ∈ farTwoFreeMultiplierList)
    (hQ : 11 ^ j * A ≤ oddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * A)) (hrMod : r % 3 = 1)
    (hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) :
    False :=
  no_terminal_of_weight_4038_4039_core_checked (core_checked hw)
    (fermat_checked hw) hw hj hA hQ hr hrMod hrPrime hy hDvd hSeed

/-- Each exterior odd part satisfying the valuation and congruence bounds has
a complementary factor that cannot divide the normalized eleven seed. -/
theorem no_terminal_of_weight_4038_4039_exterior_at_2362 {w j d r y : ℕ}
    (hw : 4038 ≤ w ∧ w ≤ 4039) (hj : j ≤ 7) (hd : d ∈ exteriorPrimeCatalog4039)
    (hQ : 11 ^ j * d ≤ oddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * d)) (hrMod : r % 3 = 1)
    (_hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) :
    False :=
  no_terminal_of_weight_4038_4039_exterior_checked (exterior_checked hw)
    hw hj hd hQ hr hrMod hy hDvd hSeed

#print axioms no_terminal_of_weight_4038_4039_core_at_2362
#print axioms no_terminal_of_weight_4038_4039_exterior_at_2362

end OMA.Erdos1052Z11Weight4038And4039Checks
