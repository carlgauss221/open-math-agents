import Erdos1052Z11FarTwoSeedShapeThrough1726
import Erdos1052Z11NearNineCatalogData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTwoSeedShapeThrough1726

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList near_nine_prime_tree_valid)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farNinePrimeTree)
open OMA.Erdos1052Z11FarSeedProductOrderThrough1726
  (farSeedIndicesThrough1726 farSeedProductListCheck result_of_far_seed_product_list_check)
open OMA.Erdos1052Z11FarTwoSeedShapeThrough1726 (far_two_seed_shape_not_dvd_through_1726)
open private mem_take_while_of_sorted from Erdos1052Z11FarSmallBinaryTwoExteriorArithmetic

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 10000

private def factorCutoff : ℕ := 8485744205971886341549170

private def smallNearFactors : List ℕ :=
  nearNinePrimeList.takeWhile (fun d => decide (d ≤ factorCutoff))

private def extraFactors : List ℕ :=
  [1571367446443149456510463, 2160630238859330502701887]

private theorem factor_le_of_product {d f : ℕ} (hf : 58922351164924629223 ≤ f)
    (hProd : 2 * (d * f) ≤ 10 ^ 45) : d ≤ factorCutoff := by
  calc
    d ≤ (10 ^ 45) / (2 * 58922351164924629223) := by
      apply (Nat.le_div_iff_mul_le (by decide)).mpr
      calc
        d * (2 * 58922351164924629223) = 2 * (d * 58922351164924629223) := by ac_rfl
        _ ≤ 2 * (d * f) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hf)
        _ ≤ _ := hProd
    _ = factorCutoff := by decide +kernel

private theorem mem_small_near_factors {d : ℕ} (hd : d ∈ nearNinePrimeList)
    (hCut : d ≤ factorCutoff) : d ∈ smallNearFactors :=
  mem_take_while_of_sorted (p := fun x => x ≤ factorCutoff) (fun huv hv => huv.trans hv)
    (CoreTree.valid_spec near_nine_prime_tree_valid).2.1 hd hCut

private theorem small_near_factors_checked :
    smallNearFactors.all (fun d => farNinePrimeTree.contains d || decide (d ∈ extraFactors)) = true := by
  decide +kernel

private theorem small_near_factor_cases {d : ℕ} (hd : d ∈ smallNearFactors) :
    d ∈ farNinePrimeList ∨ d ∈ extraFactors := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp small_near_factors_checked d hd) with hFar | hExtra
  · exact Or.inl (CoreTree.mem_of_contains hFar)
  · exact Or.inr (of_decide_eq_true hExtra)

/-- Products in the near range for which a factor is absent from the far catalog. -/
private def extraProducts : List ℕ :=
  extraFactors.flatMap fun d =>
    (smallNearFactors.filter (fun f => decide (d ≠ f ∧ 2 * (d * f) ≤ 10 ^ 45))).map (fun f => d * f)

private theorem extra_product_mem {d f : ℕ} (hd : d ∈ extraFactors) (hf : f ∈ smallNearFactors)
    (hNe : d ≠ f) (hProd : 2 * (d * f) ≤ 10 ^ 45) : d * f ∈ extraProducts := by
  exact List.mem_flatMap.mpr ⟨d, hd,
    List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true ⟨hNe, hProd⟩⟩, rfl⟩⟩

private theorem extra_products_checked : farSeedProductListCheck extraProducts = true := by
  decide +kernel

/-- The near successor shapes with two distinct earlier exterior factors
are absent from the thirteen seeds in the window through eleven exponent 1726. -/
theorem near_two_seed_shape_not_dvd_through_1726 {a t d f j x : ℕ}
    (hIdx : (a, t) ∈ farSeedIndicesThrough1726)
    (hd : d ∈ nearNinePrimeList) (hf : f ∈ nearNinePrimeList)
    (hNe : d ≠ f) (hj : j ≤ 4) (hProd : 2 * (d * f) ≤ 10 ^ 45)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 10 ^ 45)
    (hxOrder : 4 * t ∣ x - 1) (hxEq : x = 2 * 11 ^ j * (d * f) - 1) :
    ¬ x ∣ a ^ (2 * t) + 1 := by
  have hRange := (CoreTree.valid_spec near_nine_prime_tree_valid).2.2
  have hdSmall := mem_small_near_factors hd (factor_le_of_product (hRange f hf).1 hProd)
  have hProdSwap : 2 * (f * d) ≤ 10 ^ 45 := Nat.mul_comm d f ▸ hProd
  have hfSmall := mem_small_near_factors hf (factor_le_of_product (hRange d hd).1 hProdSwap)
  have hExtra (hM : d * f ∈ extraProducts) : ¬ x ∣ a ^ (2 * t) + 1 :=
    result_of_far_seed_product_list_check extra_products_checked
      hIdx hM (hj.trans (by decide : 4 ≤ 42)) hxLo hxHi hxOrder hxEq
  rcases small_near_factor_cases hdSmall with hdFar | hdNew
  · rcases small_near_factor_cases hfSmall with hfFar | hfNew
    · exact far_two_seed_shape_not_dvd_through_1726 hIdx hdFar hfFar hNe hj hProd hxLo hxHi hxOrder hxEq
    · exact hExtra (Nat.mul_comm f d ▸ extra_product_mem hfNew hdSmall hNe.symm hProdSwap)
  · exact hExtra (extra_product_mem hdNew hfSmall hNe hProd)

#print axioms near_two_seed_shape_not_dvd_through_1726

end OMA.Erdos1052Z11NearTwoSeedShapeThrough1726
