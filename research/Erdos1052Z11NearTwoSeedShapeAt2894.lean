import Erdos1052Z11FarTwoSeedShapeAt2894
import Erdos1052Z11NearTwoSeedShapeThrough1726

namespace OMA.Erdos1052Z11SeedShapesAt2894

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList near_nine_prime_tree_valid)
open private factor_le_of_product mem_small_near_factors small_near_factor_cases
  extraProducts extra_product_mem from Erdos1052Z11NearTwoSeedShapeThrough1726

set_option maxRecDepth 22000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 16000

private theorem extra_products_checked : seedProductListCheckAt2894 false extraProducts = true := by
  decide +kernel

/-- A near successor supported by two distinct earlier exterior primes cannot
divide the raw eleven seed at exponent 2894. -/
theorem near_two_eleven_shape_not_dvd_at_2894 {d f j x : ℕ}
    (hd : d ∈ nearNinePrimeList) (hf : f ∈ nearNinePrimeList)
    (hNe : d ≠ f) (hj : j ≤ 4) (hProd : 2 * (d * f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * 1447 ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (d * f) - 1) :
    ¬ x ∣ 11 ^ 2894 + 1 := by
  have hRange := (CoreTree.valid_spec near_nine_prime_tree_valid).2.2
  have hdSmall := mem_small_near_factors hd (factor_le_of_product (hRange f hf).1 hProd)
  have hProdSwap : 2 * (f * d) ≤ 10 ^ 45 := Nat.mul_comm d f ▸ hProd
  have hfSmall := mem_small_near_factors hf (factor_le_of_product (hRange d hd).1 hProdSwap)
  have hExtra (hM : d * f ∈ extraProducts) : ¬ x ∣ 11 ^ 2894 + 1 :=
    result_of_seed_product_check_at_2894 extra_products_checked
      (by decide : (11, 1447) ∈ newSeedIndicesAt2894 false) hM (hj.trans (by decide : 4 ≤ 42)) hxLo hxHi hxOrder hxEq
  rcases small_near_factor_cases hdSmall with hdFar | hdNew
  · rcases small_near_factor_cases hfSmall with hfFar | hfNew
    · exact far_two_seed_shape_not_dvd_at_2894 (by decide : (11, 1447) ∈ seedIndicesAt2894) hdFar hfFar hNe hj hProd hxLo hxHi hxOrder hxEq
    · exact hExtra (Nat.mul_comm f d ▸ extra_product_mem hfNew hdSmall hNe.symm hProdSwap)
  · exact hExtra (extra_product_mem hdNew hfSmall hNe hProd)

#print axioms near_two_eleven_shape_not_dvd_at_2894

end OMA.Erdos1052Z11SeedShapesAt2894
