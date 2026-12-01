import Erdos1052Z11Exclude2894TwoLargeNonseeds
import Erdos1052Z11SeedWindowObstruction
import Erdos1052Z11ElevenSeedShapesAt2918
import Erdos1052Z11PrefixSeedExclusionAt2918
import Erdos1052Z11SplitNonseedWeightsAt2918

namespace OMA.Erdos1052Z11Exclude2918

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Exclude2894TwoLargeNonseeds (core45_eleven_exponent_ge_2918_at_most_six_large)
open OMA.Erdos1052Z11SeedShapeObstructionsAt2894 (FarSeedShapeChecks NearSeedShapeChecks)
open OMA.Erdos1052Z11SeedWindowObstruction (SeedWindowChecks core45_false_of_seed_window_checks)
open OMA.Erdos1052Z11CompositeSeedBlocksAt2894 (binary_sophie_composite_blocks_at_2894)
open OMA.Erdos1052Z11ElevenSeedShapesAt2918
  (far_core_eleven_shape_not_dvd_at_2918 far_one_eleven_shape_not_dvd_at_2918
    far_two_eleven_shape_not_dvd_at_2918 near_core_eleven_shape_not_dvd_at_2918
    near_one_eleven_shape_not_dvd_at_2918 near_two_eleven_shape_not_dvd_at_2918)
open OMA.Erdos1052Z11SplitNonseedWeightsAt2918
  (eleven_supplier_weight_le_5045_at_2918 core45_binary_half_cases_at_2918_after_weight_cut
    core45_binary_half_mem_at_2918)
open OMA.Erdos1052Z11SplitNonseedWeightsAt2894 (splitSupplierBinaryHalvesAt2894)
open OMA.Erdos1052Z11PrefixSeedExclusionAt2894
  (far_prefix_prime_not_dvd_binary_at_2894 near_prefix_prime_not_dvd_binary_at_2894)
open OMA.Erdos1052Z11PrefixSeedExclusionAt2918
  (far_prefix_prime_not_dvd_eleven_at_2918 near_prefix_prime_not_dvd_eleven_at_2918)
open OMA.Erdos1052Z11SeedProductOrderBelow2764 (seedIndicesBelow2764)
open OMA.Erdos1052Z11SixLargePrimeElevenHalf (core45_eleven_half_prime_at_six_large)
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 34000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 18000

private theorem eleven_seed_composite_at_2918 :
    let Y := (1 + (11 : ℕ) ^ 2918) / 122
    1 < Y ∧ ¬ Y.Prime := by
  let Y := (1 + (11 : ℕ) ^ 2918) / 122
  have hY : 2 < Y ∧ FermatCheck Y 2 10200 := by dsimp only [Y, FermatCheck]; decide +kernel
  exact ⟨(by decide : (1 : ℕ) ≤ 2).trans_lt hY.1, not_prime_of_fermat_check (by decide) hY.1 hY.2⟩

private theorem far_checks_at_2918 : FarSeedShapeChecks 11 1459 :=
  ⟨far_core_eleven_shape_not_dvd_at_2918, far_one_eleven_shape_not_dvd_at_2918,
    far_two_eleven_shape_not_dvd_at_2918⟩

private theorem near_checks_at_2918 : NearSeedShapeChecks 11 1459 :=
  ⟨near_core_eleven_shape_not_dvd_at_2918, near_one_eleven_shape_not_dvd_at_2918,
    near_two_eleven_shape_not_dvd_at_2918⟩

/-- Both possible counts of large primes outside the seeds exclude the
   eleven exponent 2918. -/
theorem core45_eleven_ne_2918_at_most_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → n.factorization 11 ≠ 2918 := by
  intro P T G hCount hG he
  let m := padicValNat 2 n
  let s := m / 2
  change m % 4 = 2 at hm4
  have hmEq : m = 2 * s := by dsimp only [s]; omega
  have hIndex := core45_binary_half_mem_at_2918 h hS hm4 he4 hb hCore he hCount hG
  have hBinary : ∃ A D : ℕ, A * D = (2 ^ (2 * s) + 1) / 5 ∧ 1 < A ∧ 1 < D ∧
      (¬ A.Prime ∨ ¬ D.Prime) ∧
      ((s ≠ 3041 ∧ s ≠ 5147 ∧ s ≠ 5323) → ¬ A.Prime ∧ ¬ D.Prime) := by
    obtain ⟨A, D, hEq, hA, hD, hOne, hBoth⟩ := binary_sophie_composite_blocks_at_2894 hIndex
    have hBase : (1 : ℕ) ≤ 10 ^ 361 := by decide +kernel
    exact ⟨A, D, hEq, hBase.trans_lt hA, hBase.trans_lt hD, hOne, hBoth⟩
  have hData : SeedWindowChecks s 1459 5045 :=
    { binaryBlocks := hBinary
      elevenComposite := eleven_seed_composite_at_2918
      farBinaryPrefix := fun _ hp => far_prefix_prime_not_dvd_binary_at_2894 hp hIndex
      nearBinaryPrefix := fun _ hp => near_prefix_prime_not_dvd_binary_at_2894 hp hIndex
      farElevenPrefix := fun _ => far_prefix_prime_not_dvd_eleven_at_2918
      nearElevenPrefix := fun _ => near_prefix_prime_not_dvd_eleven_at_2918
      farElevenShapes := far_checks_at_2918
      nearElevenShapes := near_checks_at_2918
      elevenWeightBound := eleven_supplier_weight_le_5045_at_2918 }
  have hSmallIndex (hCap : 2 * s ≤ 4 * (1414 + 5045) / 3) :
      (2, s) ∈ seedIndicesBelow2764 ∧ s ≠ 3041 ∧ s ≠ 5147 ∧ s ≠ 5323 := by
    have hmHi : m ≤ 8612 := by omega
    obtain ⟨_, hsCases, hsOld⟩ :=
      core45_binary_half_cases_at_2918_after_weight_cut h hS hm4 he4 hb hCore he hCount hG hmHi
    have hsGood := (by decide +kernel : ∀ k ∈ splitSupplierBinaryHalvesAt2894,
      k ≠ 3041 ∧ k ≠ 5147 ∧ k ≠ 5323) s hsCases
    exact ⟨hsOld, hsGood⟩
  exact core45_false_of_seed_window_checks h hS hm4 he4 hb hCore hmEq he hData hSmallIndex hCount hG

private theorem prime_half_eq_1459 {t : ℕ} (ht : t.Prime) (hLo : 1459 ≤ t) (hHi : t < 1471) : t = 1459 := by
  interval_cases t <;> norm_num at ht
  rfl

/-- The first surviving eleven half-index is at least 1471. -/
theorem core45_eleven_exponent_ge_2942_at_most_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 2942 ≤ n.factorization 11 := by
  intro P T G hCount hG
  have heLo := core45_eleven_exponent_ge_2918_at_most_six_large h hS hm4 he4 hb hCore hCount hG
  have heNe := core45_eleven_ne_2918_at_most_six_large h hS hm4 he4 hb hCore hCount hG
  have ht := core45_eleven_half_prime_at_six_large h hS hm4 he4 hb hCore hCount hG
  by_contra! heHi
  have htEq := prime_half_eq_1459 ht (by omega) (by omega)
  omega

#print axioms core45_eleven_ne_2918_at_most_six_large
#print axioms core45_eleven_exponent_ge_2942_at_most_six_large

end OMA.Erdos1052Z11Exclude2918
