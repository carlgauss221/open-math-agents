import Erdos1052Z11NearTwoSeedShapeBelow2362
import Erdos1052Z11NearTwoSeedShapeThrough1726
import Erdos1052Z11FarTwoSeedShapeBelow2764
import Erdos1052Z11SeedProductOrderBelow2764
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTwoSeedShapeBelow2764

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList near_nine_prime_tree_valid)
open OMA.Erdos1052Z11NearTwoSeedShapeBelow2362 (near_two_seed_shape_not_dvd_below_2362)
open OMA.Erdos1052Z11FarTwoSeedShapeBelow2764 (far_two_seed_shape_not_dvd_below_2764)
open OMA.Erdos1052Z11SeedProductOrderBelow2764
  (seedIndicesBelow2764 seedProductListCheck seed_index_mem_split result_of_seed_product_list_check)
open private factor_le_of_product mem_small_near_factors small_near_factor_cases
  extraProducts extra_product_mem from Erdos1052Z11NearTwoSeedShapeThrough1726

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 15000

private theorem extra_products_checked : seedProductListCheck extraProducts = true := by
  decide +kernel

/-- A near successor with two distinct earlier exterior factors cannot
divide a raw seed at any of the listed indices for the window below 2764. -/
theorem near_two_seed_shape_not_dvd_below_2764 {a t d f j x : ℕ}
    (hIdx : (a, t) ∈ seedIndicesBelow2764)
    (hd : d ∈ nearNinePrimeList) (hf : f ∈ nearNinePrimeList)
    (hNe : d ≠ f) (hj : j ≤ 4) (hProd : 2 * (d * f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (d * f) - 1) :
    ¬ x ∣ a ^ (2 * t) + 1 := by
  rcases seed_index_mem_split hIdx with hOld | hNew
  · exact near_two_seed_shape_not_dvd_below_2362 hOld hd hf hNe hj hProd hxLo hxHi hxOrder hxEq
  have hRange := (CoreTree.valid_spec near_nine_prime_tree_valid).2.2
  have hdSmall := mem_small_near_factors hd (factor_le_of_product (hRange f hf).1 hProd)
  have hProdSwap : 2 * (f * d) ≤ 10 ^ 45 := Nat.mul_comm d f ▸ hProd
  have hfSmall := mem_small_near_factors hf (factor_le_of_product (hRange d hd).1 hProdSwap)
  have hExtra (hM : d * f ∈ extraProducts) : ¬ x ∣ a ^ (2 * t) + 1 :=
    result_of_seed_product_list_check extra_products_checked
      hNew hM (hj.trans (by decide : 4 ≤ 42)) hxLo hxHi hxOrder hxEq
  rcases small_near_factor_cases hdSmall with hdFar | hdNew
  · rcases small_near_factor_cases hfSmall with hfFar | hfNew
    · exact far_two_seed_shape_not_dvd_below_2764 hIdx hdFar hfFar hNe hj hProd hxLo hxHi hxOrder hxEq
    · exact hExtra (Nat.mul_comm f d ▸ extra_product_mem hfNew hdSmall hNe.symm hProdSwap)
  · exact hExtra (extra_product_mem hdNew hfSmall hNe hProd)

#print axioms near_two_seed_shape_not_dvd_below_2764

end OMA.Erdos1052Z11NearTwoSeedShapeBelow2764
