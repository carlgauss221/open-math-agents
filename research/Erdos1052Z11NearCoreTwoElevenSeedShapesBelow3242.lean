import Erdos1052Z11FarCoreTwoElevenSeedShapesBelow3242
import Erdos1052Z11NearSmallBinaryCoreOrderChecks
import Erdos1052Z11NearTwoSeedShapeThrough1726

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3242

open OMA.Erdos1052Z11SeedIndexDataBelow3242 (elevenHalvesBelow3242)

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearSmallBinaryCoreOrderChecks
  (smallBinaryCoreMultiplierTree small_binary_core_product_covered)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList near_nine_prime_tree_valid)
open private factor_le_of_product mem_small_near_factors small_near_factor_cases
  extraProducts extra_product_mem from Erdos1052Z11NearTwoSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_core_multipliers_checked :
    elevenSeedProductListCheckBelow3242 smallBinaryCoreMultiplierTree.toList = true :=
  (eleven_seed_product_check_take_drop_below_3242 (n := 524)
    (eleven_seed_product_check_take_drop_below_3242 (n := 262)
      (eleven_seed_product_check_take_drop_below_3242 (n := 131)
        (by decide +kernel)
        (by decide +kernel))
      (eleven_seed_product_check_take_drop_below_3242 (n := 131)
        (by decide +kernel)
        (by decide +kernel)))
    (eleven_seed_product_check_take_drop_below_3242 (n := 262)
      (eleven_seed_product_check_take_drop_below_3242 (n := 131)
        (by decide +kernel)
        (by decide +kernel))
      (eleven_seed_product_check_take_drop_below_3242 (n := 131)
        (by decide +kernel)
        (by decide +kernel))))

/-- A near successor supported entirely by its enlarged core cannot divide the
raw eleven seed at one of the five admitted exponents. -/
theorem near_core_eleven_shape_not_dvd_below_3242 {t b c j x : ℕ} {F : Finset ℕ}
    (hIndex : t ∈ elevenHalvesBelow3242)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 4) (hj : j ≤ 42)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (∏ f ∈ F, f) - 1) :
    ¬ x ∣ 11 ^ (2 * t) + 1 := by
  let M := ∏ f ∈ F, f
  have hBound : 2 * M ≤ 10 ^ 45 := calc
    2 * M ≤ 2 * 11 ^ j * M := Nat.mul_le_mul_right M
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    _ ≤ 10 ^ 45 := by
      have hExpanded : 2 * 11 ^ j * M - 1 < 10 ^ 45 := hxEq ▸ hxHi
      omega
  have hM : M ∈ smallBinaryCoreMultiplierTree.toList :=
    small_binary_core_product_covered hb hc hF hCard hBound
  exact result_of_eleven_seed_product_check_below_3242 near_core_multipliers_checked
    hIndex hM hj hxLo hxHi hxOrder hxEq

#print axioms near_core_eleven_shape_not_dvd_below_3242

private theorem extra_products_checked : elevenSeedProductListCheckBelow3242 extraProducts = true := by
  decide +kernel

/-- A near successor supported by two distinct earlier exterior primes cannot
divide the raw eleven seed at one of the five admitted exponents. -/
theorem near_two_eleven_shape_not_dvd_below_3242 {t d f j x : ℕ}
    (hIndex : t ∈ elevenHalvesBelow3242)
    (hd : d ∈ nearNinePrimeList) (hf : f ∈ nearNinePrimeList)
    (hNe : d ≠ f) (hj : j ≤ 4) (hProd : 2 * (d * f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (d * f) - 1) :
    ¬ x ∣ 11 ^ (2 * t) + 1 := by
  have hRange := (CoreTree.valid_spec near_nine_prime_tree_valid).2.2
  have hdSmall := mem_small_near_factors hd (factor_le_of_product (hRange f hf).1 hProd)
  have hProdSwap : 2 * (f * d) ≤ 10 ^ 45 := Nat.mul_comm d f ▸ hProd
  have hfSmall := mem_small_near_factors hf (factor_le_of_product (hRange d hd).1 hProdSwap)
  have hExtra (hM : d * f ∈ extraProducts) : ¬ x ∣ 11 ^ (2 * t) + 1 :=
    result_of_eleven_seed_product_check_below_3242 extra_products_checked
      hIndex hM (hj.trans (by decide : 4 ≤ 42)) hxLo hxHi hxOrder hxEq
  rcases small_near_factor_cases hdSmall with hdFar | hdNew
  · rcases small_near_factor_cases hfSmall with hfFar | hfNew
    · exact far_two_eleven_shape_not_dvd_below_3242 hIndex hdFar hfFar hNe hj hProd hxLo hxHi hxOrder hxEq
    · exact hExtra (Nat.mul_comm f d ▸ extra_product_mem hfNew hdSmall hNe.symm hProdSwap)
  · exact hExtra (extra_product_mem hdNew hfSmall hNe hProd)

#print axioms near_two_eleven_shape_not_dvd_below_3242

end OMA.Erdos1052Z11ElevenSeedShapesBelow3242
