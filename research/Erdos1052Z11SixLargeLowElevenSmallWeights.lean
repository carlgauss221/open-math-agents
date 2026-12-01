import Erdos1052Z11NearSixLargeSevenSmallWeight
import Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget
import Erdos1052Z11Core45ElevenSmallFactorAt386Or838
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeLowElevenSmallWeights

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixLargeSevenSmallWeight (core45_near_six_large_seven_small_weight_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget (core45_six_large_eleven_prefix_weight_budget)
open OMA.Erdos1052Z11Core45ElevenSmallFactorAt386Or838
  (core45_eleven_small_factor_of_single_large_at_386_or_838)
open private weight_le_of_disjoint_prefix from Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1024

/-- At exponent 382 the seven-prime close prefix bounds the small weight
budget. The distant prefix gives the sharper bound in its own profile. -/
theorem core45_six_large_small_weight_at_382 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → n.factorization 11 = 382 →
      W ≤ 1528 ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → W ≤ 1370) := by
  intro P T S G W hCount hG he382
  let U := S.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
  have htPrime : (n.factorization 11 / 2).Prime := by
    rw [he382]
    decide
  have htHi : n.factorization 11 / 2 ≤ 487 := by omega
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : W ≤ 1370 := by
    have hBudget := (core45_six_large_eleven_prefix_weight_budget h hS hm4 he4 hb hCore
      hCount hG htPrime htHi).2 hAbsent
    change W + 149 * U.card ≤ 1370 at hBudget
    omega
  refine ⟨?_, hFar⟩
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    obtain ⟨A, hAS, hACard, _, hAWeight⟩ :=
      core45_near_six_large_seven_small_weight_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG
    have hPartition : S.card + G.card = T.card := by
      simpa only [S, G, not_le] using
        Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
    have hSCard : S.card ≤ 14 := by omega
    have hSmall (p : ℕ) (hp : p ∈ S) : padicValNat 2 (p + 1) ≤ 150 :=
      binary_weight_le_of_bound (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2) (by decide +kernel)
    have hBound := weight_le_of_disjoint_prefix (U := ∅) hAS (Finset.empty_subset S) (by simp)
      hSCard hAWeight (by simp) hSmall
    change W + 149 * (∅ : Finset ℕ).card ≤ 478 + 150 * (14 - A.card) at hBound
    rw [Finset.card_empty, hACard] at hBound
    omega
  · exact (hFar (fun c hc hcD => hClose ⟨c, hc, hcD⟩)).trans (by decide)

/-- At exponent 386 a unique large eleven factor reserves one small
exterior with binary successor weight one. -/
theorem core45_six_large_small_weight_at_386 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → E.card = 1 → n.factorization 11 = 386 →
      W ≤ 1453 ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → W ≤ 1221) := by
  intro P T S G E W hCount hG hE he386
  let U := S.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
  have htPrime : (n.factorization 11 / 2).Prime := by
    rw [he386]
    decide
  have htHi : n.factorization 11 / 2 ≤ 487 := by omega
  have hU : U.Nonempty :=
    core45_eleven_small_factor_of_single_large_at_386_or_838 h hS hm4 he4 hb hCore hE (Or.inl he386)
  have hUCard : 0 < U.card := Finset.card_pos.mpr hU
  obtain ⟨hAll, hFar⟩ := core45_six_large_eleven_prefix_weight_budget h hS hm4 he4 hb hCore
    hCount hG htPrime htHi
  change W + 149 * U.card ≤ 1602 at hAll
  refine ⟨by omega, ?_⟩
  intro hAbsent
  have hBudget := hFar hAbsent
  change W + 149 * U.card ≤ 1370 at hBudget
  omega

#print axioms core45_six_large_small_weight_at_382
#print axioms core45_six_large_small_weight_at_386

end OMA.Erdos1052Z11SixLargeLowElevenSmallWeights
