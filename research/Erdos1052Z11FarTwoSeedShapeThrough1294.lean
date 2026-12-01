import Erdos1052Z11FarTwoSeedShapeThrough1294Part1
import Erdos1052Z11FarTwoSeedShapeThrough1294Part2
import Erdos1052Z11FarTwoSeedShapeThrough1294Part3
import Erdos1052Z11FarTwoSeedShapeThrough1294Part4
import Erdos1052Z11FarTwoSeedShapeThrough1294Part5
import Erdos1052Z11FarTwoSeedShapeThrough1294Part6

namespace OMA.Erdos1052Z11FarTwoSeedShapeThrough1294

open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks (twoExteriorLeftFactors twoExteriorProducts)
open OMA.Erdos1052Z11FarSeedProductOrderThrough1294 (farSeedProductListCheck)

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks (two_exterior_product_mem)
open OMA.Erdos1052Z11FarSeedProductOrderThrough1294
  (farSeedIndicesThrough1294 result_of_far_seed_product_list_check)

private theorem all_two_exterior_products_checked :
    farSeedProductListCheck (twoExteriorProducts twoExteriorLeftFactors) = true :=
  check_take_drop (lefts := twoExteriorLeftFactors) (n := 4) checked_part_1
    (check_take_drop (lefts := (twoExteriorLeftFactors.drop 4)) (n := 5) checked_part_2
      (check_take_drop (lefts := ((twoExteriorLeftFactors.drop 4).drop 5)) (n := 6) checked_part_3
        (check_take_drop (lefts := (((twoExteriorLeftFactors.drop 4).drop 5).drop 6)) (n := 7) checked_part_4
          (check_take_drop (lefts := ((((twoExteriorLeftFactors.drop 4).drop 5).drop 6).drop 7)) (n := 11) checked_part_5
            (checked_part_6)))))

/-- A candidate with two distinct earlier exterior factors does not divide
any remaining seed in the window through eleven exponent 1294. -/
theorem far_two_seed_shape_not_dvd_through_1294 {a t d f j x : ℕ}
    (hIdx : (a, t) ∈ farSeedIndicesThrough1294)
    (hd : d ∈ farNinePrimeList) (hf : f ∈ farNinePrimeList)
    (hNe : d ≠ f) (hj : j ≤ 4) (hProd : 2 * (d * f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (d * f) - 1) :
    ¬ x ∣ a ^ (2 * t) + 1 := by
  have hM : d * f ∈ twoExteriorProducts twoExteriorLeftFactors := by
    rcases lt_or_gt_of_ne hNe with hLt | hGt
    · exact two_exterior_product_mem hd hf hLt hProd
    · rw [Nat.mul_comm d f] at hProd ⊢
      exact two_exterior_product_mem hf hd hGt hProd
  exact result_of_far_seed_product_list_check all_two_exterior_products_checked
    hIdx hM (hj.trans (by decide : 4 ≤ 42)) hxLo hxHi hxOrder hxEq

#print axioms far_two_seed_shape_not_dvd_through_1294

end OMA.Erdos1052Z11FarTwoSeedShapeThrough1294
