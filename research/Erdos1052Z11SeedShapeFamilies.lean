import Erdos1052Z11ElevenSeedShapeBatches
import Erdos1052Z11FarSmallBinaryMultiplierData
import Erdos1052Z11FarSmallBinaryTwoExteriorArithmetic

namespace OMA.Erdos1052Z11ElevenSeedShapesThrough10179

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorProducts mem_oneExteriorProducts)
open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks
  (twoExteriorProducts twoExteriorLeftFactors two_exterior_product_mem)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList near_nine_prime_tree_valid)
open OMA.Erdos1052Z11NearSmallBinaryCoreOrderChecks
  (smallBinaryCoreMultiplierTree small_binary_core_product_covered)
open OMA.Erdos1052Z11NearSmallBinaryOneExteriorChecks (two_free_multiplier_mem)
open OMA.Erdos1052Z11NearOneSeedShapeThrough1726 (nearOneSeedProducts near_one_seed_product_mem)
open OMA.Erdos1052Z11NearOneSeedShapeBelow2362 (nearOneSeedParts flatten_near_one_seed_parts)
open private factor_le_of_product mem_small_near_factors small_near_factor_cases
  extra_product_mem from Erdos1052Z11NearTwoSeedShapeThrough1726

def farCoreShapeProduct (b : ℕ) : ℕ :=
  elevenSupportShapeProduct 42 (farSmallBinaryCoreMultiplierList b)

def farOneShapeProduct : ℕ :=
  elevenSupportShapeProduct 23 (farNinePrimeList.flatMap oneExteriorProducts)

def farTwoShapeProduct : ℕ :=
  elevenSupportShapeProduct 4 (twoExteriorProducts twoExteriorLeftFactors)

def nearCoreShapeProduct : ℕ :=
  elevenSupportShapeProduct 42 smallBinaryCoreMultiplierTree.toList

def nearOneShapeProduct (i : ℕ) : ℕ :=
  elevenSupportShapeProduct 23 ((nearOneShapeParents i).flatMap nearOneSeedProducts)

def nearExtraTwoShapeProduct : ℕ :=
  elevenSupportShapeProduct 4 nearExtraShapeCoefficients

theorem far_core_shape_dvd_product {b j M x : ℕ}
    (_hb : b ∈ partners) (hM : M ∈ farSmallBinaryCoreMultiplierList b) (hj : j ≤ 42)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxEq : x = 2 * 11 ^ j * M - 1) :
    x ∣ farCoreShapeProduct b :=
  seed_shape_dvd_support_product hM hj hxLo hxHi hxEq

theorem far_one_shape_dvd_product {d M j x : ℕ}
    (hd : d ∈ farNinePrimeList) (hM : M ∈ farTwoFreeMultiplierList) (hj : j ≤ 23)
    (hProd : 2 * (d * M) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxEq : x = 2 * 11 ^ j * (d * M) - 1) :
    x ∣ farOneShapeProduct := by
  have hm : d * M ∈ farNinePrimeList.flatMap oneExteriorProducts :=
    List.mem_flatMap.mpr ⟨d, hd, mem_oneExteriorProducts hM hProd⟩
  exact seed_shape_dvd_support_product hm hj hxLo hxHi hxEq

theorem far_two_shape_dvd_product {d f j x : ℕ}
    (hd : d ∈ farNinePrimeList) (hf : f ∈ farNinePrimeList)
    (hNe : d ≠ f) (hj : j ≤ 4) (hProd : 2 * (d * f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxEq : x = 2 * 11 ^ j * (d * f) - 1) :
    x ∣ farTwoShapeProduct := by
  have hM : d * f ∈ twoExteriorProducts twoExteriorLeftFactors := by
    rcases lt_or_gt_of_ne hNe with hLt | hGt
    · exact two_exterior_product_mem hd hf hLt hProd
    · rw [Nat.mul_comm d f] at hProd ⊢
      exact two_exterior_product_mem hf hd hGt hProd
  exact seed_shape_dvd_support_product hM hj hxLo hxHi hxEq

theorem near_core_shape_dvd_product {b c j x : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 4) (hj : j ≤ 42)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxEq : x = 2 * 11 ^ j * (∏ f ∈ F, f) - 1) :
    x ∣ nearCoreShapeProduct := by
  let M := ∏ f ∈ F, f
  have hBound : 2 * M ≤ 10 ^ 45 := calc
    2 * M ≤ 2 * 11 ^ j * M := Nat.mul_le_mul_right M
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    _ ≤ 10 ^ 45 := by
      have hExpanded : 2 * 11 ^ j * M - 1 < 10 ^ 45 := hxEq ▸ hxHi
      omega
  have hM : M ∈ smallBinaryCoreMultiplierTree.toList :=
    small_binary_core_product_covered hb hc hF hCard hBound
  exact seed_shape_dvd_support_product hM hj hxLo hxHi hxEq

theorem near_one_shape_dvd_product {b c d j x : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ nearNinePrimeList) (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 2)
    (hj : j ≤ 23) (hProd : 2 * (d * ∏ f ∈ F, f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxEq : x = 2 * 11 ^ j * (d * ∏ f ∈ F, f) - 1) :
    ∃ i < 8, x ∣ nearOneShapeProduct i := by
  rw [← flatten_near_one_seed_parts] at hd
  obtain ⟨ds, hDs, hdDs⟩ := List.mem_flatten.mp hd
  obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hDs
  have hInPart : d ∈ nearOneShapeParents i := by
    simpa only [nearOneShapeParents, getElem!_pos nearOneSeedParts i hi, hEq] using hdDs
  have hM : d * (∏ f ∈ F, f) ∈ (nearOneShapeParents i).flatMap nearOneSeedProducts :=
    List.mem_flatMap.mpr ⟨d, hInPart,
      near_one_seed_product_mem (two_free_multiplier_mem hb hc hF hCard) hProd⟩
  exact ⟨i, hi, seed_shape_dvd_support_product hM hj hxLo hxHi hxEq⟩

theorem near_two_shape_dvd_product {d f j x : ℕ}
    (hd : d ∈ nearNinePrimeList) (hf : f ∈ nearNinePrimeList)
    (hNe : d ≠ f) (hj : j ≤ 4) (hProd : 2 * (d * f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxEq : x = 2 * 11 ^ j * (d * f) - 1) :
    x ∣ farTwoShapeProduct ∨ x ∣ nearExtraTwoShapeProduct := by
  have hRange := (CoreTree.valid_spec near_nine_prime_tree_valid).2.2
  have hdSmall := mem_small_near_factors hd (factor_le_of_product (hRange f hf).1 hProd)
  have hProdSwap : 2 * (f * d) ≤ 10 ^ 45 := Nat.mul_comm d f ▸ hProd
  have hfSmall := mem_small_near_factors hf (factor_le_of_product (hRange d hd).1 hProdSwap)
  have hExtra (hM : d * f ∈ nearExtraShapeCoefficients) : x ∣ nearExtraTwoShapeProduct :=
    seed_shape_dvd_support_product hM hj hxLo hxHi hxEq
  rcases small_near_factor_cases hdSmall with hdFar | hdNew
  · rcases small_near_factor_cases hfSmall with hfFar | hfNew
    · exact Or.inl (far_two_shape_dvd_product hdFar hfFar hNe hj hProd hxLo hxHi hxEq)
    · exact Or.inr (hExtra (Nat.mul_comm f d ▸ extra_product_mem hfNew hdSmall hNe.symm hProdSwap))
  · exact Or.inr (hExtra (extra_product_mem hdNew hfSmall hNe hProd))

#print axioms far_core_shape_dvd_product
#print axioms far_one_shape_dvd_product
#print axioms far_two_shape_dvd_product
#print axioms near_core_shape_dvd_product
#print axioms near_one_shape_dvd_product
#print axioms near_two_shape_dvd_product

end OMA.Erdos1052Z11ElevenSeedShapesThrough10179
