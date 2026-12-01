import Erdos1052Z11ExcludeBelow3242
import Erdos1052Z11SeedWindowObstruction
import Erdos1052Z11SeedIndexCatalogBelow3778
import Erdos1052Z11SplitNonseedWeightsBelow3778
import Erdos1052Z11PrefixSeedExclusionBelow3778
import Erdos1052Z11BinarySeedBlocksBelow3778
import Erdos1052Z11ElevenSeedCompositenessBelow3778
import Erdos1052Z11ElevenSeedShapesBelow3778

namespace OMA.Erdos1052Z11ExcludeBelow3778

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExcludeBelow3242 (core45_eleven_exponent_ge_3242_at_most_six_large)
open OMA.Erdos1052Z11SeedWindowObstruction (SeedWindowChecksIf core45_false_of_seed_window_checks_if)
open OMA.Erdos1052Z11SeedIndexDataBelow3778
  (elevenHalvesBelow3778 core45_eleven_half_mem_below_3778 core45_binary_half_mem_below_3778)
open OMA.Erdos1052Z11SplitNonseedWeightsBelow3778
  (eleven_supplier_weight_le_6478_below_3778 core45_binary_half_cases_below_3778_after_weight_cut
    splitSupplierBinaryHalvesBelow3778)
open OMA.Erdos1052Z11BinarySeedBlocksBelow3778 (binary_seed_blocks_below_3778)
open OMA.Erdos1052Z11ElevenSeedCompositenessBelow3778 (eleven_seed_composite_below_3778)
open OMA.Erdos1052Z11PrefixSeedExclusionBelow3778
  (far_prefix_prime_not_dvd_binary_below_3778 far_prefix_prime_not_dvd_eleven_below_3778
    near_prefix_prime_not_dvd_binary_below_3778 near_prefix_prime_not_dvd_eleven_below_3778)
open OMA.Erdos1052Z11ElevenSeedShapesBelow3778
  (far_core_eleven_shape_not_dvd_below_3778 far_one_eleven_shape_not_dvd_below_3778
    far_two_eleven_shape_not_dvd_below_3778 near_core_eleven_shape_not_dvd_below_3778
    near_one_eleven_shape_not_dvd_below_3778 near_two_eleven_shape_not_dvd_below_3778)
open OMA.Erdos1052Z11SeedProductOrderBelow2764 (seedIndicesBelow2764)

set_option maxRecDepth 18000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 5000

/-- The ten remaining eleven half-indices from 1621 up to 1889 are excluded in both
   45-prime cores under the stated exterior counts. -/
theorem core45_eleven_exponent_ge_3778_at_most_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 3778 ≤ n.factorization 11 := by
  intro P T G hCount hG
  have heLo := core45_eleven_exponent_ge_3242_at_most_six_large h hS hm4 he4 hb hCore hCount hG
  by_contra! heHi
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let t := e / 2
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmEq : m = 2 * s := by dsimp only [s]; omega
  have heEq : e = 2 * t := by dsimp only [t]; omega
  have ht : t ∈ elevenHalvesBelow3778 :=
    core45_eleven_half_mem_below_3778 h hS hm4 he4 hb hCore heLo heHi hCount hG
  have hs := core45_binary_half_mem_below_3778 h hS hm4 he4 hb hCore ht hCount hG
  have hBinary : ∃ A D : ℕ, A * D = (2 ^ (2 * s) + 1) / 5 ∧ 1 < A ∧ 1 < D ∧
      (¬ A.Prime ∨ ¬ D.Prime) ∧
      ((s ≠ 3041 ∧ s ≠ 5323) → ¬ A.Prime ∧ ¬ D.Prime) := by
    exact binary_seed_blocks_below_3778 h hS hm4 he4 hb hCore hmEq hs
  have hY := eleven_seed_composite_below_3778 ht
  have hData : SeedWindowChecksIf s t 6478 (s ≠ 3041 ∧ s ≠ 5323) :=
    { binaryBlocks := hBinary
      elevenComposite := hY
      farBinaryPrefix := fun _ hp => far_prefix_prime_not_dvd_binary_below_3778 hp hs
      nearBinaryPrefix := fun _ hp => near_prefix_prime_not_dvd_binary_below_3778 hp hs
      farElevenPrefix := fun _ hp => far_prefix_prime_not_dvd_eleven_below_3778 hp ht
      nearElevenPrefix := fun _ hp => near_prefix_prime_not_dvd_eleven_below_3778 hp ht
      farElevenShapes := ⟨far_core_eleven_shape_not_dvd_below_3778 ht,
        far_one_eleven_shape_not_dvd_below_3778 ht, far_two_eleven_shape_not_dvd_below_3778 ht⟩
      nearElevenShapes := ⟨near_core_eleven_shape_not_dvd_below_3778 ht,
        near_one_eleven_shape_not_dvd_below_3778 ht, near_two_eleven_shape_not_dvd_below_3778 ht⟩
      elevenWeightBound := eleven_supplier_weight_le_6478_below_3778 ht }
  have hSmallIndex (hCap : 2 * s ≤ 4 * (1414 + 6478) / 3) :
      (2, s) ∈ seedIndicesBelow2764 ∧ s ≠ 3041 ∧ s ≠ 5323 := by
    have hmHi : m ≤ 10522 := by omega
    obtain ⟨_, hsCases, hsOld⟩ :=
      core45_binary_half_cases_below_3778_after_weight_cut h hS hm4 he4 hb hCore hCount hG hmHi
    have hsGood := (by decide +kernel : ∀ k ∈ splitSupplierBinaryHalvesBelow3778,
      k ≠ 3041 ∧ k ≠ 5323) s hsCases
    exact ⟨hsOld, hsGood⟩
  exact core45_false_of_seed_window_checks_if h hS hm4 he4 hb hCore hmEq heEq hData
    (by omega) hSmallIndex hCount hG

#print axioms core45_eleven_exponent_ge_3778_at_most_six_large

end OMA.Erdos1052Z11ExcludeBelow3778
