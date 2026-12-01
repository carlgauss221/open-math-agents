import Erdos1052Z11Weight4036And4037ChecksSoundness
import Erdos1052Z11Weight4036And4037ChecksCore4036
import Erdos1052Z11Weight4036And4037ChecksExterior4036Part0
import Erdos1052Z11Weight4036And4037ChecksExterior4036Part1
import Erdos1052Z11Weight4036And4037ChecksExterior4036Part2
import Erdos1052Z11Weight4036And4037ChecksExterior4036Part3
import Erdos1052Z11Weight4036And4037ChecksExterior4036Part4
import Erdos1052Z11Weight4036And4037ChecksExterior4036Part5
import Erdos1052Z11Weight4036And4037ChecksExterior4036Part6
import Erdos1052Z11Weight4036And4037ChecksExterior4036Part7
import Erdos1052Z11Weight4036And4037ChecksExterior4036Part8
import Erdos1052Z11Weight4036And4037ChecksExterior4036Part9
import Erdos1052Z11Weight4036And4037ChecksExterior4036Part10
import Erdos1052Z11Weight4036And4037ChecksExterior4036Part11
import Erdos1052Z11Weight4036And4037ChecksFermat4036Part0
import Erdos1052Z11Weight4036And4037ChecksFermat4036Part1
import Erdos1052Z11Weight4036And4037ChecksCore4037
import Erdos1052Z11Weight4036And4037ChecksExterior4037Part0
import Erdos1052Z11Weight4036And4037ChecksExterior4037Part1
import Erdos1052Z11Weight4036And4037ChecksExterior4037Part2
import Erdos1052Z11Weight4036And4037ChecksExterior4037Part3
import Erdos1052Z11Weight4036And4037ChecksExterior4037Part4
import Erdos1052Z11Weight4036And4037ChecksExterior4037Part5
import Erdos1052Z11Weight4036And4037ChecksExterior4037Part6
import Erdos1052Z11Weight4036And4037ChecksExterior4037Part7
import Erdos1052Z11Weight4036And4037ChecksExterior4037Part8
import Erdos1052Z11Weight4036And4037ChecksExterior4037Part9
import Erdos1052Z11Weight4036And4037ChecksExterior4037Part10
import Erdos1052Z11Weight4036And4037ChecksExterior4037Part11
import Erdos1052Z11Weight4036And4037ChecksFermat4037Part0
import Erdos1052Z11Weight4036And4037ChecksFermat4037Part1

namespace OMA.Erdos1052Z11Weight4036And4037Checks

open OMA.Erdos1052Z11ThreeFreeMultipliers (farThreeFreeMultiplierList)
open OMA.Erdos1052Z11ExteriorCatalogAt4037Data (exteriorPrimeCatalog4037)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362)
open OMA.Erdos1052Z11TerminalTightOddDataAt2362 (tightOddPartLimit2362)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362 fermatRowGood2362)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private theorem core_checked {w : ℕ} (hw : 4036 ≤ w ∧ w ≤ 4037) :
    weight4036And4037CoreCheck w = true := by
  rcases weight_4036_4037_cases hw with rfl | rfl
  · exact weight_4036_core_checked
  · exact weight_4037_core_checked

private theorem exterior_checked {w : ℕ} (hw : 4036 ≤ w ∧ w ≤ 4037) :
    weight4036And4037ExteriorCheck w exteriorPrimeCatalog4037 = true := by
  rcases weight_4036_4037_cases hw with rfl | rfl
  · exact (weight_4036_4037_exterior_check_take_drop (n := 263) (catalog := (exteriorPrimeCatalog4037))
      weight_4036_exterior_part0_checked
      (weight_4036_4037_exterior_check_take_drop (n := 393) (catalog := (exteriorPrimeCatalog4037 |>.drop 263))
      weight_4036_exterior_part1_checked
      (weight_4036_4037_exterior_check_take_drop (n := 430) (catalog := (exteriorPrimeCatalog4037 |>.drop 263 |>.drop 393))
      weight_4036_exterior_part2_checked
      (weight_4036_4037_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4037 |>.drop 263 |>.drop 393 |>.drop 430))
      weight_4036_exterior_part3_checked
      (weight_4036_4037_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4037 |>.drop 263 |>.drop 393 |>.drop 430 |>.drop 504))
      weight_4036_exterior_part4_checked
      (weight_4036_4037_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4037 |>.drop 263 |>.drop 393 |>.drop 430 |>.drop 504 |>.drop 504))
      weight_4036_exterior_part5_checked
      (weight_4036_4037_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4037 |>.drop 263 |>.drop 393 |>.drop 430 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4036_exterior_part6_checked
      (weight_4036_4037_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4037 |>.drop 263 |>.drop 393 |>.drop 430 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4036_exterior_part7_checked
      (weight_4036_4037_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4037 |>.drop 263 |>.drop 393 |>.drop 430 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4036_exterior_part8_checked
      (weight_4036_4037_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4037 |>.drop 263 |>.drop 393 |>.drop 430 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4036_exterior_part9_checked
      (weight_4036_4037_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4037 |>.drop 263 |>.drop 393 |>.drop 430 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4036_exterior_part10_checked
      weight_4036_exterior_part11_checked)))))))))))
  · exact (weight_4036_4037_exterior_check_take_drop (n := 253) (catalog := (exteriorPrimeCatalog4037))
      weight_4037_exterior_part0_checked
      (weight_4036_4037_exterior_check_take_drop (n := 340) (catalog := (exteriorPrimeCatalog4037 |>.drop 253))
      weight_4037_exterior_part1_checked
      (weight_4036_4037_exterior_check_take_drop (n := 430) (catalog := (exteriorPrimeCatalog4037 |>.drop 253 |>.drop 340))
      weight_4037_exterior_part2_checked
      (weight_4036_4037_exterior_check_take_drop (n := 430) (catalog := (exteriorPrimeCatalog4037 |>.drop 253 |>.drop 340 |>.drop 430))
      weight_4037_exterior_part3_checked
      (weight_4036_4037_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4037 |>.drop 253 |>.drop 340 |>.drop 430 |>.drop 430))
      weight_4037_exterior_part4_checked
      (weight_4036_4037_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4037 |>.drop 253 |>.drop 340 |>.drop 430 |>.drop 430 |>.drop 504))
      weight_4037_exterior_part5_checked
      (weight_4036_4037_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4037 |>.drop 253 |>.drop 340 |>.drop 430 |>.drop 430 |>.drop 504 |>.drop 504))
      weight_4037_exterior_part6_checked
      (weight_4036_4037_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4037 |>.drop 253 |>.drop 340 |>.drop 430 |>.drop 430 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4037_exterior_part7_checked
      (weight_4036_4037_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4037 |>.drop 253 |>.drop 340 |>.drop 430 |>.drop 430 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4037_exterior_part8_checked
      (weight_4036_4037_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4037 |>.drop 253 |>.drop 340 |>.drop 430 |>.drop 430 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4037_exterior_part9_checked
      (weight_4036_4037_exterior_check_take_drop (n := 504) (catalog := (exteriorPrimeCatalog4037 |>.drop 253 |>.drop 340 |>.drop 430 |>.drop 430 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504))
      weight_4037_exterior_part10_checked
      weight_4037_exterior_part11_checked)))))))))))

private theorem fermat_checked {w : ℕ} (hw : 4036 ≤ w ∧ w ≤ 4037) :
    (weight4036And4037FermatRows w).all (fun row => decide (fermatRowGood2362 (w, row.1, row.2))) =
      true := by
  rcases weight_4036_4037_cases hw with rfl | rfl
  · rw [← List.take_append_drop 2 (weight4036And4037FermatRows 4036), List.all_append,
        weight_4036_fermat_part0_checked, weight_4036_fermat_part1_checked]
    rfl
  · rw [← List.take_append_drop 2 (weight4036And4037FermatRows 4037), List.all_append,
        weight_4037_fermat_part0_checked, weight_4037_fermat_part1_checked]
    rfl

/-- Exclude core-supported odd parts in this valuation range. -/
theorem no_terminal_of_weight_4036_4037_core_at_2362 {w j A r y : ℕ}
    (hw : 4036 ≤ w ∧ w ≤ 4037) (hj : j ≤ 26) (hA : A ∈ farThreeFreeMultiplierList)
    (hQ : 11 ^ j * A ≤ tightOddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * A)) (hrMod : r % 3 = 1)
    (hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) :
    False :=
  no_terminal_of_weight_4036_4037_core_checked (core_checked hw)
    (fermat_checked hw) hw hj hA hQ hr hrMod hrPrime hy hDvd hSeed

/-- Each exterior odd part satisfying the valuation and congruence bounds has
a complementary factor that cannot divide the normalized eleven seed. -/
theorem no_terminal_of_weight_4036_4037_exterior_at_2362 {w j d r y : ℕ}
    (hw : 4036 ≤ w ∧ w ≤ 4037) (hj : j ≤ 8) (hd : d ∈ exteriorPrimeCatalog4037)
    (hQ : 11 ^ j * d ≤ tightOddPartLimit2362 w)
    (hr : r = nonseedValue2362 w (11 ^ j * d)) (hrMod : r % 3 = 1)
    (_hrPrime : r.Prime) (hy : r < y) (hDvd : r ∣ y + 1) (hSeed : y ∣ elevenSeed2362) :
    False :=
  no_terminal_of_weight_4036_4037_exterior_checked (exterior_checked hw)
    hw hj hd hQ hr hrMod hy hDvd hSeed

#print axioms no_terminal_of_weight_4036_4037_core_at_2362
#print axioms no_terminal_of_weight_4036_4037_exterior_at_2362

end OMA.Erdos1052Z11Weight4036And4037Checks
