import Erdos1052Z11SeedProductOrderAt2894
import Erdos1052Z11FarTwoSeedShapeBelow2764

namespace OMA.Erdos1052Z11SeedShapesAt2894

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks
  (twoExteriorLeftFactors twoExteriorProducts two_exterior_product_mem)
open OMA.Erdos1052Z11FarTwoSeedShapeBelow2764 (far_two_seed_shape_not_dvd_below_2764)

set_option maxRecDepth 22000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 16000

private theorem check_two_take_drop {lefts : List ℕ} {n : ℕ}
    (hTake : seedProductListCheckAt2894 true (twoExteriorProducts (lefts.take n)) = true)
    (hDrop : seedProductListCheckAt2894 true (twoExteriorProducts (lefts.drop n)) = true) :
    seedProductListCheckAt2894 true (twoExteriorProducts lefts) = true := by
  unfold seedProductListCheckAt2894 twoExteriorProducts at *
  rw [← List.take_append_drop n lefts, List.flatMap_append, List.all_append, hTake, hDrop]
  rfl

private theorem all_two_exterior_products_checked :
    seedProductListCheckAt2894 true (twoExteriorProducts twoExteriorLeftFactors) = true :=
  check_two_take_drop (n := 4) (by decide +kernel)
    (check_two_take_drop (n := 5) (by decide +kernel)
      (check_two_take_drop (n := 6) (by decide +kernel)
        (check_two_take_drop (n := 7) (by decide +kernel)
          (check_two_take_drop (n := 11) (by decide +kernel) (by decide +kernel)))))

/-- The two-factor successor shapes exclude divisibility of all seed rows below the cutoff. -/
theorem far_two_seed_shape_not_dvd_at_2894 {a t d f j x : ℕ}
    (hIdx : (a, t) ∈ seedIndicesAt2894)
    (hd : d ∈ farNinePrimeList) (hf : f ∈ farNinePrimeList)
    (hNe : d ≠ f) (hj : j ≤ 4) (hProd : 2 * (d * f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (d * f) - 1) :
    ¬ x ∣ a ^ (2 * t) + 1 := by
  rcases seed_index_cases_at_2894 hIdx with hOld | hNew
  · exact far_two_seed_shape_not_dvd_below_2764 hOld hd hf hNe hj hProd hxLo hxHi hxOrder hxEq
  · have hM : d * f ∈ twoExteriorProducts twoExteriorLeftFactors := by
      rcases lt_or_gt_of_ne hNe with hLt | hGt
      · exact two_exterior_product_mem hd hf hLt hProd
      · rw [Nat.mul_comm d f] at hProd ⊢
        exact two_exterior_product_mem hf hd hGt hProd
    exact result_of_seed_product_check_at_2894 all_two_exterior_products_checked
      hNew hM (hj.trans (by decide : 4 ≤ 42)) hxLo hxHi hxOrder hxEq

#print axioms far_two_seed_shape_not_dvd_at_2894

end OMA.Erdos1052Z11SeedShapesAt2894
