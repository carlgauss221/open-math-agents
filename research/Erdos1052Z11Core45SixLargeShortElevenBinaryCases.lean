import Erdos1052Z11Core45SixLargeShortElevenCases
import Erdos1052Z11Core45ShortElevenCofactor
import Erdos1052Z11Core45SixLargeThreeNonseedElevenTerminalBound
import Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget
import Erdos1052Z11SixLargeEarlySmallBinarySupport
import Erdos1052Z11LowElevenSuccessorWeight

namespace OMA.Erdos1052Z11Core45SixLargeShortElevenBinaryCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45SixLargeShortElevenCases (core45_six_large_short_eleven_cases)
open OMA.Erdos1052Z11Core45ShortElevenCofactor (core45_short_eleven_seed_cofactor)
open OMA.Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
  (core45_six_large_three_nonseed_requires_eleven_link)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_six_large_small_binary_weight_bounds)
open OMA.Erdos1052Z11Core45LowElevenRemainingNonseedWeight
  (core45_remaining_nonseed_weight_of_isolated_eleven_link)
open OMA.Erdos1052Z11Core45LowElevenThreeNonseeds (core45_three_nonseed_weight_of_two_in_eleven_cluster)
open OMA.Erdos1052Z11Core45LowElevenLinkedBinaryCases (core45_six_large_three_nonseed_exterior_weight)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedTerminalBound (elevenTerminalExponent)
open OMA.Erdos1052Z11Core45SixLargeIndexCases (core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget (core45_six_large_joint_seed_prefix_weight_budget)
open OMA.Erdos1052Z11Core45ElevenSmallFactorThrough914
  (core45_eleven_small_factor_of_single_large_at_838_842_898_914)
open OMA.Erdos1052Z11SixLargeEarlySmallBinarySupport (core45_six_large_early_small_binary_support)
open OMA.Erdos1052Z11LowElevenSuccessorWeight
  (shortElevenSmallFactorSuccessorWeightCutoff short_eleven_successor_weight_impossible_of_small_factor)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)

set_option maxRecDepth 18000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 5000

private def earlyBinaryIndices : List ℕ :=
  [2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251]

private def shortElevenExponents : List ℕ := [838, 842, 898, 914]

private def shortWeightCap (w s : ℕ) : ℕ :=
  w + if s = 3041 then 149 else 0

private def rowAdmissible (w : ℕ) (row : ℕ × ℕ) : Prop :=
  let (e, s) := row
  let W := shortWeightCap w s
  s < 392 + W + shortElevenSmallFactorSuccessorWeightCutoff e ∨
    3 * s + 1 ≤ 2 * (389 + W + (elevenTerminalExponent e - 63))

private instance (w : ℕ) (row : ℕ × ℕ) : Decidable (rowAdmissible w row) := by
  unfold rowAdmissible
  infer_instance

/-- The remaining pairs (eleven exponent, binary half-index) below 1138. -/
def shortElevenBinaryPairs : List (ℕ × ℕ) :=
  [(838,2657),(838,2659),(838,2897),(838,2971),(838,3041),
   (842,2657),(842,2659),(842,2897),(842,2971),(842,3041),
   (898,2657),(898,2659),(898,2897),(898,2971),(898,3011),(898,3041),(898,3083),
   (914,2657),(914,2659),(914,2897),(914,2971),(914,3011),(914,3041),(914,3083)]

/-- The remaining pairs when neither of the close primes divides n. -/
def shortElevenBinaryPairsFar : List (ℕ × ℕ) :=
  [(838,2657),(838,2659),(842,2657),(842,2659),
   (898,2657),(898,2659),(898,2897),(914,2657),(914,2659),(914,2897)]

private theorem checked_short_pairs :
    (shortElevenExponents.product earlyBinaryIndices).filter (fun row => decide (rowAdmissible 1155 row)) =
      shortElevenBinaryPairs := by
  decide +kernel

private theorem checked_short_far_pairs :
    (shortElevenExponents.product earlyBinaryIndices).filter (fun row => decide (rowAdmissible 923 row)) =
      shortElevenBinaryPairsFar := by
  decide +kernel

/-- The remaining pairs under the seven-prime close-profile weight budget. -/
def shortElevenBinaryPairsNear : List (ℕ × ℕ) :=
  [(838,2657),(838,2659),(838,2897),(838,3041),
   (842,2657),(842,2659),(842,2897),(842,3041),
   (898,2657),(898,2659),(898,2897),(898,2971),(898,3011),(898,3041),
   (914,2657),(914,2659),(914,2897),(914,2971),(914,3011),(914,3041)]

theorem short_eleven_binary_pairs_near_length : shortElevenBinaryPairsNear.length = 20 := by
  decide

private theorem checked_short_near_pairs :
    (shortElevenExponents.product earlyBinaryIndices).filter (fun row => decide (rowAdmissible 1081 row)) =
      shortElevenBinaryPairsNear := by
  decide +kernel

/-- The short eleven window gives the common catalogs and the refined
close catalog under the tighter joint weight budget. -/
theorem core45_six_large_short_eleven_binary_cases_with_near_budget {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 6 → e < 1138 →
      (e, m / 2) ∈ shortElevenBinaryPairs ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) → (e, m / 2) ∈ shortElevenBinaryPairsFar) ∧
        (let S := T.filter (fun p => p ≤ 10 ^ 45)
          let U := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
          let V := S.filter (fun p => p ∣ (2 ^ m + 1) / 5)
          let W := ∑ p ∈ S, padicValNat 2 (p + 1)
          W + 149 * (U.card + V.card) ≤ 1528 →
            W ≤ 1081 + (if m / 2 = 3041 then 149 else 0) ∧
              (e, m / 2) ∈ shortElevenBinaryPairsNear) := by
  intro P T G m e hCount hG heHi
  let s := m / 2
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let W := ∑ p ∈ S, w p
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let L := elevenTerminalExponent e - 63
  let C := shortElevenSmallFactorSuccessorWeightCutoff e
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let U := S.filter (fun p => p ∣ Y)
  let V := S.filter (fun p => p ∣ X)
  obtain ⟨hB, hE, hN, heCases⟩ := core45_six_large_short_eleven_cases h hS hm4 he4 hb hCore hCount hG heHi
  change e = 838 ∨ e = 842 ∨ e = 898 ∨ e = 914 at heCases
  obtain ⟨⟨y, hyE, r, hrN, hrDvd⟩, _⟩ :=
    core45_six_large_three_nonseed_requires_eleven_link h hS hm4 he4 hb hCore hCount hG hB hE hN
  change y ∈ E at hyE
  change r ∈ N at hrN
  obtain ⟨d, hd, hdY, hyCap⟩ := core45_short_eleven_seed_cofactor h hS hm4 he4 hb hCore hE heCases y hyE
  change d * y = Y at hdY
  change y + 1 ≤ 2 ^ L at hyCap
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hyPos : 1 ≤ y := (by decide : (1 : ℕ) ≤ 10 ^ 45).trans (Finset.mem_filter.mp hyG).2.le
  have hrW : w r < C := by
    by_contra! hrLarge
    have hrPower : (2 : ℕ) ^ C ∣ r + 1 := (pow_dvd_pow 2 hrLarge).trans pow_padicValNat_dvd
    exact short_eleven_successor_weight_impossible_of_small_factor heCases hd hyPos hdY hrDvd hrPower
  have hVal := core45_six_large_three_nonseed_exterior_weight h hS hm4 he4 hb hCore hG hN
  change m = W + (∑ p ∈ N, w p) + 382 at hVal
  have hmEq : m = 2 * s := by
    change m % 4 = 2 at hm4
    dsimp only [s]
    omega
  have hmFourth : 2 * (m / 4) + 1 = s := by
    change m % 4 = 2 at hm4
    dsimp only [s]
    omega
  have hLimits : s < 392 + W + C ∨ 3 * s + 1 ≤ 2 * (389 + W + L) := by
    by_cases hMore : ∃ q ∈ N, q ≠ r ∧ (q ∣ y + 1 ∨ q ∣ r + 1)
    · obtain ⟨q, hqN, hqr, hPath⟩ := hMore
      have hWeight := core45_three_nonseed_weight_of_two_in_eleven_cluster h hS hm4 he4 hb hCore
        hE hN y hyE hyCap r hrN hrDvd q hqN hqr hPath
      change (∑ p ∈ N, w p) ≤ m / 4 + L + 7 at hWeight
      exact Or.inr (by omega)
    · have hOnly (q : ℕ) (hq : q ∈ N) (hqr : q ≠ r) : ¬ (q ∣ y + 1 ∨ q ∣ r + 1) :=
        fun hPath => hMore ⟨q, hq, hqr, hPath⟩
      have hWeight := core45_remaining_nonseed_weight_of_isolated_eleven_link h hS hm4 he4 hb hCore
        hE hN y hyE r hrN hOnly
      change (∑ p ∈ N.erase r, w p) ≤ m / 2 + 10 at hWeight
      rw [← Finset.sum_erase_add N w hrN] at hVal
      change (∑ p ∈ N.erase r, w p) ≤ s + 10 at hWeight
      exact Or.inl (by omega)
  have hW := (core45_six_large_small_binary_weight_bounds h hS hm4 he4 hb hCore hCount hG).1
  change W ≤ 1528 at hW
  have hCL : C ≤ 1576 ∧ L ≤ 3095 := by
    dsimp only [C, L]
    rcases heCases with he | he | he | he <;> rw [he] <;> decide
  have hsHi : s ≤ 3503 := by omega
  have hCat := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore (by omega : m ≤ 109630)).1
  have hsShort : s ∈ nearEighteenBinaryHalfIndices.filter (fun t => t ≤ 3503) :=
    List.mem_filter.mpr ⟨hCat, decide_eq_true hsHi⟩
  rw [show nearEighteenBinaryHalfIndices.filter (fun t => t ≤ 3503) = earlyBinaryIndices by decide +kernel] at hsShort
  have hsFinset : s ∈ ({2657,2659,2897,2971,3011,3041,3083,3217,3251} : Finset ℕ) := by
    simpa [earlyBinaryIndices] using hsShort
  obtain ⟨hV, hVMore⟩ :=
    core45_six_large_early_small_binary_support h hS hm4 he4 hb hCore hCount hG hB hsFinset
  change 1 ≤ V.card at hV
  change s ≠ 3041 → 2 ≤ V.card at hVMore
  have hU : U.Nonempty :=
    core45_eleven_small_factor_of_single_large_at_838_842_898_914 h hS hm4 he4 hb hCore hE heCases
  have hUCard : 0 < U.card := Finset.card_pos.mpr hU
  have htPrime : (e / 2).Prime :=
    (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).2.2.2 hE
  obtain ⟨hAll, hFar⟩ := core45_six_large_joint_seed_prefix_weight_budget h hS hm4 he4 hb hCore
    hCount hG htPrime (by omega)
  change W + 149 * (U.card + V.card) ≤ 1602 at hAll
  change (∀ c ∈ closePrimes, ¬ c ∣ n) → W + 149 * (U.card + V.card) ≤ 1370 at hFar
  have hCap {w₀ : ℕ} (hBound : W + 149 * (U.card + V.card) ≤ w₀ + 447) :
      W ≤ shortWeightCap w₀ s := by
    unfold shortWeightCap
    split_ifs with hs
    · omega
    · have hVMore := hVMore hs
      omega
  have hRow {w₀ : ℕ} (hMax : W ≤ shortWeightCap w₀ s) : rowAdmissible w₀ (e, s) := by
    change s < 392 + shortWeightCap w₀ s + C ∨
      3 * s + 1 ≤ 2 * (389 + shortWeightCap w₀ s + L)
    omega
  have hGrid : (e, s) ∈ shortElevenExponents.product earlyBinaryIndices :=
    List.mem_product.mpr ⟨by simpa [shortElevenExponents] using heCases, hsShort⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← checked_short_pairs]
    exact List.mem_filter.mpr ⟨hGrid, decide_eq_true (hRow (hCap hAll))⟩
  · intro hAbsent
    rw [← checked_short_far_pairs]
    exact List.mem_filter.mpr ⟨hGrid, decide_eq_true (hRow (hCap (hFar hAbsent)))⟩
  · change W + 149 * (U.card + V.card) ≤ 1528 →
      W ≤ shortWeightCap 1081 s ∧ (e, s) ∈ shortElevenBinaryPairsNear
    intro hNearBudget
    have hNear := hCap (w₀ := 1081) hNearBudget
    refine ⟨hNear, ?_⟩
    rw [← checked_short_near_pairs]
    exact List.mem_filter.mpr ⟨hGrid, decide_eq_true (hRow hNear)⟩

/-- The short eleven window leaves the displayed finite pairs in both cores. -/
theorem core45_six_large_short_eleven_binary_cases {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 6 → e < 1138 →
      (e, m / 2) ∈ shortElevenBinaryPairs ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) → (e, m / 2) ∈ shortElevenBinaryPairsFar) := by
  intro P T G m e hCount hG heHi
  obtain ⟨hAll, hFar, _⟩ :=
    core45_six_large_short_eleven_binary_cases_with_near_budget h hS hm4 he4 hb hCore hCount hG heHi
  exact ⟨hAll, hFar⟩

#print axioms short_eleven_binary_pairs_near_length
#print axioms core45_six_large_short_eleven_binary_cases_with_near_budget
#print axioms core45_six_large_short_eleven_binary_cases

end OMA.Erdos1052Z11Core45SixLargeShortElevenBinaryCases
