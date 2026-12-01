import Erdos1052Z11Exclude2918
import Erdos1052Z11SeedWindowObstruction
import Erdos1052Z11SeedIndexCatalogBelow3166
import Erdos1052Z11SplitNonseedWeightsBelow3166
import Erdos1052Z11PrefixSeedExclusionBelow3166
import Erdos1052Z11BinarySeedBlocksBelow3166
import Erdos1052Z11ElevenSeedCompositenessBelow3166
import Erdos1052Z11ElevenSeedShapesBelow3166
import Erdos1052Z11PrimeElevenSeedAt2998Obstruction

namespace OMA.Erdos1052Z11ExcludeBelow3166

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Exclude2918 (core45_eleven_exponent_ge_2942_at_most_six_large)
open OMA.Erdos1052Z11SeedWindowObstruction (SeedWindowChecks core45_false_of_seed_window_checks)
open OMA.Erdos1052Z11SeedIndexDataBelow3166
  (elevenHalvesBelow3166 core45_eleven_half_mem_below_3166 core45_binary_half_mem_below_3166)
open OMA.Erdos1052Z11SplitNonseedWeightsBelow3166
  (eleven_supplier_weight_le_5391_below_3166 core45_binary_half_cases_below_3166_after_weight_cut
    splitSupplierBinaryHalvesBelow3166)
open OMA.Erdos1052Z11BinarySeedBlocksBelow3166 (binary_seed_blocks_below_3166)
open OMA.Erdos1052Z11ElevenSeedCompositenessBelow3166 (eleven_seed_composite_below_3166)
open OMA.Erdos1052Z11PrefixSeedExclusionBelow3166
  (far_prefix_prime_not_dvd_binary_below_3166 far_prefix_prime_not_dvd_eleven_below_3166
    near_prefix_prime_not_dvd_binary_below_3166 near_prefix_prime_not_dvd_eleven_below_3166)
open OMA.Erdos1052Z11ElevenSeedShapesBelow3166
  (far_core_eleven_shape_not_dvd_below_3166 far_one_eleven_shape_not_dvd_below_3166
    far_two_eleven_shape_not_dvd_below_3166 near_core_eleven_shape_not_dvd_below_3166
    near_one_eleven_shape_not_dvd_below_3166 near_two_eleven_shape_not_dvd_below_3166)
open OMA.Erdos1052Z11PrimeElevenSeedAt2998Obstruction (core45_eleven_seed_not_prime_at_2998)
open OMA.Erdos1052Z11SeedProductOrderBelow2764 (seedIndicesBelow2764)

set_option maxRecDepth 18000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 5000

/-- The five remaining eleven half-indices below 1583 are excluded in both
   45-prime cores under the stated exterior counts. -/
theorem core45_eleven_exponent_ge_3166_at_most_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 3166 ≤ n.factorization 11 := by
  intro P T G hCount hG
  have heLo := core45_eleven_exponent_ge_2942_at_most_six_large h hS hm4 he4 hb hCore hCount hG
  by_contra! heHi
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let t := e / 2
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmEq : m = 2 * s := by dsimp only [s]; omega
  have heEq : e = 2 * t := by dsimp only [t]; omega
  have ht : t ∈ elevenHalvesBelow3166 :=
    core45_eleven_half_mem_below_3166 h hS hm4 he4 hb hCore heLo heHi hCount hG
  have hs := core45_binary_half_mem_below_3166 h hS hm4 he4 hb hCore ht hCount hG
  have hBinary : ∃ A D : ℕ, A * D = (2 ^ (2 * s) + 1) / 5 ∧ 1 < A ∧ 1 < D ∧
      (¬ A.Prime ∨ ¬ D.Prime) ∧
      ((s ≠ 3041 ∧ s ≠ 5147 ∧ s ≠ 5323) → ¬ A.Prime ∧ ¬ D.Prime) := by
    rw [← hmEq]
    exact binary_seed_blocks_below_3166 hm4 hs
  have hY : let Y := (1 + (11 : ℕ) ^ (2 * t)) / 122
      1 < Y ∧ ¬ Y.Prime := by
    dsimp only
    rw [← heEq]
    have hCases : t = 1471 ∨ t = 1487 ∨ t = 1499 ∨ t = 1511 ∨ t = 1559 := by
      simpa only [elevenHalvesBelow3166, List.mem_cons, List.not_mem_nil, or_false] using ht
    by_cases heExceptional : e = 2998
    · rw [heExceptional]
      exact ⟨by decide +kernel, core45_eleven_seed_not_prime_at_2998 h hS hm4 he4 hb hCore heExceptional⟩
    · have heComposite : e = 2942 ∨ e = 2974 ∨ e = 3022 ∨ e = 3118 := by omega
      exact eleven_seed_composite_below_3166 heComposite
  have hData : SeedWindowChecks s t 5391 :=
    { binaryBlocks := hBinary
      elevenComposite := hY
      farBinaryPrefix := fun _ hp => far_prefix_prime_not_dvd_binary_below_3166 hp hs
      nearBinaryPrefix := fun _ hp => near_prefix_prime_not_dvd_binary_below_3166 hp hs
      farElevenPrefix := fun _ hp => far_prefix_prime_not_dvd_eleven_below_3166 hp ht
      nearElevenPrefix := fun _ hp => near_prefix_prime_not_dvd_eleven_below_3166 hp ht
      farElevenShapes := ⟨far_core_eleven_shape_not_dvd_below_3166 ht,
        far_one_eleven_shape_not_dvd_below_3166 ht, far_two_eleven_shape_not_dvd_below_3166 ht⟩
      nearElevenShapes := ⟨near_core_eleven_shape_not_dvd_below_3166 ht,
        near_one_eleven_shape_not_dvd_below_3166 ht, near_two_eleven_shape_not_dvd_below_3166 ht⟩
      elevenWeightBound := eleven_supplier_weight_le_5391_below_3166 ht }
  have hSmallIndex (hCap : 2 * s ≤ 4 * (1414 + 5391) / 3) :
      (2, s) ∈ seedIndicesBelow2764 ∧ s ≠ 3041 ∧ s ≠ 5147 ∧ s ≠ 5323 := by
    have hmHi : m ≤ 9073 := by omega
    obtain ⟨_, hsCases, hsOld⟩ :=
      core45_binary_half_cases_below_3166_after_weight_cut h hS hm4 he4 hb hCore hCount hG hmHi
    have hsGood := (by decide +kernel : ∀ k ∈ splitSupplierBinaryHalvesBelow3166,
      k ≠ 3041 ∧ k ≠ 5147 ∧ k ≠ 5323) s hsCases
    exact ⟨hsOld, hsGood⟩
  exact core45_false_of_seed_window_checks h hS hm4 he4 hb hCore hmEq heEq hData hSmallIndex hCount hG

#print axioms core45_eleven_exponent_ge_3166_at_most_six_large

end OMA.Erdos1052Z11ExcludeBelow3166
