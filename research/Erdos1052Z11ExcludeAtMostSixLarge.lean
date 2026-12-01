import Erdos1052Z11SixLargeElevenCap10162
import Erdos1052Z11OnlyOneLargeElevenInSixLarge
import Erdos1052Z11CompositeSeedWindowObstruction
import Erdos1052Z11FullBinarySophieBlocks
import Erdos1052Z11ElevenSeedCompositenessThrough10179
import Erdos1052Z11ElevenSeedPrefixCoprimality
import Erdos1052Z11SeedShapeProductChecks
import Erdos1052Z11BinarySeedProductAtMostSixLarge
import Erdos1052Z11FarShapeCoprimeBinaryThrough28406
import Erdos1052Z11ShapeCoprimeElevenThrough10179

namespace OMA.Erdos1052Z11ExcludeAtMostSixLarge

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeElevenCap10162 (core45_eleven_le_10162_at_most_six_large)
open OMA.Erdos1052Z11OnlyOneLargeElevenInSixLarge (core45_only_one_large_eleven_at_most_six_large)
open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve (core45_binary_half_index_mem_at_six_large)
open OMA.Erdos1052Z11ElevenHalfIndicesThrough20358 (core45_eleven_half_mem_through_20358)
open OMA.Erdos1052Z11FullBinaryPrefixExclusion
  (far_prefix_prime_not_dvd_binary_at_most_six_large near_prefix_prime_not_dvd_binary_at_most_six_large)
open OMA.Erdos1052Z11FullBinarySophieBlocks
  (core45_binary_half_mem_full_sophie_catalogue core45_binary_blocks_composite_at_most_six_large)
open OMA.Erdos1052Z11ElevenSeedCompositenessThrough10179 (core45_eleven_seed_composite_through_10179)
open OMA.Erdos1052Z11ElevenSeedPrefixCoprimality
  (far_prefix_prime_not_dvd_eleven_through_10179 near_prefix_prime_not_dvd_eleven_through_10179)
open OMA.Erdos1052Z11BinarySeedProductAtMostSixLarge
open OMA.Erdos1052Z11ElevenSeedShapesThrough10179
open OMA.Erdos1052Z11SeedShapeProductChecks
  (FarSeedShapeProductChecks SeedShapeProductChecks
    far_seed_shape_checks_of_products near_seed_shape_checks_of_products)
open OMA.Erdos1052Z11CompositeSeedWindowObstruction
  (CompositeSeedWindowChecks core45_false_of_composite_seed_window_checks)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

private theorem binary_shape_product_checks : FarSeedShapeProductChecks binarySeedProductAtMostSixLarge :=
  ⟨fun _ hb => far_core_shapes_coprime_binary_through_28406 hb,
    far_one_shapes_coprime_binary_through_28406, far_two_shapes_coprime_binary_through_28406⟩

private theorem eleven_shape_product_checks : SeedShapeProductChecks (elevenSeedProductThrough 10179) :=
  ⟨⟨fun _ hb => far_core_shapes_coprime_eleven_through_10179 hb,
      far_one_shapes_coprime_eleven_through_10179, far_two_shapes_coprime_eleven_through_10179⟩,
    near_core_shapes_coprime_eleven_through_10179, fun _ hi => near_one_shapes_coprime_eleven_through_10179 hi,
    near_extra_two_shapes_coprime_eleven_through_10179⟩

/-- In either 45-prime core, at most eighteen exterior simple primes force
at least seven exterior primes above 10^45. -/
theorem core45_at_least_seven_large_at_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → 7 ≤ G.card := by
  intro P T G hCount
  by_contra! hTooFew
  have hG : G.card ≤ 6 := by omega
  let s := padicValNat 2 n / 2
  let t := n.factorization 11 / 2
  have hmEq : padicValNat 2 n = 2 * s := by dsimp only [s]; omega
  have heEq : n.factorization 11 = 2 * t := by dsimp only [t]; omega
  have heHi : n.factorization 11 ≤ 10179 :=
    (core45_eleven_le_10162_at_most_six_large h hS hm4 he4 hb hCore hCount hG).trans (by decide)
  have htHi : 2 * t ≤ 10179 := by omega
  have hs := core45_binary_half_mem_full_sophie_catalogue h hS hm4 he4 hb hCore hCount hG
  have hsAll := core45_binary_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG
  have ht := core45_eleven_half_mem_through_20358 h hS hm4 he4 hb hCore hCount hG
  have hBinaryNorm : (2 : ℕ) ^ (2 * s) + 1 = 5 * ((2 ^ (2 * s) + 1) / 5) :=
    (Nat.mul_div_cancel' (five_dvd_binary_seed (by rw [← hmEq]; exact hm4))).symm
  have h122 : 122 ∣ 1 + (11 : ℕ) ^ (2 * t) := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index (by rw [← heEq]; exact he4) (by decide : Odd 1) (one_dvd _))
  have hElevenNorm : (11 : ℕ) ^ (2 * t) + 1 = 122 * ((1 + 11 ^ (2 * t)) / 122) :=
    (Nat.add_comm _ _).trans (Nat.mul_div_cancel' h122).symm
  have hFarBinary := far_seed_shape_checks_of_products
    binary_shape_product_checks hBinaryNorm (by decide) (by decide)
    (normalized_binary_seed_dvd_product_at_most_six_large hs)
  have hFarEleven := far_seed_shape_checks_of_products
    eleven_shape_product_checks.far hElevenNorm (by decide) (by decide)
    (normalized_eleven_seed_dvd_product ht htHi)
  have hNearEleven := near_seed_shape_checks_of_products
    eleven_shape_product_checks hElevenNorm (by decide) (by decide)
    (normalized_eleven_seed_dvd_product ht htHi)
  have hE := core45_only_one_large_eleven_at_most_six_large h hS hm4 he4 hb hCore hCount hG
  have hBlocks := core45_binary_blocks_composite_at_most_six_large h hS hm4 he4 hb hCore hCount hG
  rw [hmEq] at hBlocks
  have hY := core45_eleven_seed_composite_through_10179 h hS hm4 he4 hb hCore ht heHi
  rw [heEq] at hY
  have hData : CompositeSeedWindowChecks s t :=
    { binaryBlocks := hBlocks
      elevenComposite := hY
      farBinaryPrefix := fun _ hp hPrime => far_prefix_prime_not_dvd_binary_at_most_six_large hp hsAll hPrime
      nearBinaryPrefix := fun _ hp hPrime => near_prefix_prime_not_dvd_binary_at_most_six_large hp hsAll hPrime
      farElevenPrefix := fun _ hp hPrime => far_prefix_prime_not_dvd_eleven_through_10179 hp hPrime ht htHi
      nearElevenPrefix := fun _ hp hPrime => near_prefix_prime_not_dvd_eleven_through_10179 hp hPrime ht htHi
      farBinaryShapes := hFarBinary
      farElevenShapes := hFarEleven
      nearElevenShapes := hNearEleven }
  exact core45_false_of_composite_seed_window_checks h hS hm4 he4 hb hCore hmEq heEq hData hCount hG hE

#print axioms core45_at_least_seven_large_at_eighteen

end OMA.Erdos1052Z11ExcludeAtMostSixLarge
