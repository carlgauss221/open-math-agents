import Erdos1052Z11FarSixLargeSmallBinaryWeight
import Erdos1052Z11Core45SixLargeMiddleElevenCases
import Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
import Erdos1052Z11Core45LowElevenLinkedBinaryCases
import Erdos1052Z11Core45LowElevenRemainingNonseedWeight
import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Erdos1052Z11LowElevenSuccessorWeight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarBinaryIndexAt1138

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight (core45_far_six_large_small_binary_weight_le_1278)
open OMA.Erdos1052Z11Core45SixLargeMiddleElevenCases (core45_six_large_middle_eleven_cases)
open OMA.Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
  (core45_six_large_three_nonseed_requires_eleven_link)
open OMA.Erdos1052Z11Core45LowElevenLinkedBinaryCases (core45_six_large_three_nonseed_exterior_weight)
open OMA.Erdos1052Z11Core45LowElevenThreeNonseeds (core45_three_nonseed_weight_of_two_in_eleven_cluster)
open OMA.Erdos1052Z11Core45LowElevenRemainingNonseedWeight
  (core45_remaining_nonseed_weight_of_isolated_eleven_link)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11LowElevenSuccessorWeight (eleven_successor_weight_impossible_below_1198)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 5000

/-- At eleven exponent 1138, the distant profiles with six large exteriors
leave nine binary half-indices. -/
theorem core45_far_binary_half_mem_at_1138 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → n.factorization 11 = 1138 →
      padicValNat 2 n / 2 ∈ ([2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251] : List ℕ) := by
  intro P T G hCount hG he
  let m := padicValNat 2 n
  let e := n.factorization 11
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change e = 1138 at he
  change e % 4 = 2 at he4
  change m % 4 = 2 at hm4
  change m / 2 ∈ _
  obtain ⟨hB, hE, hN, _⟩ := core45_six_large_middle_eleven_cases h hS hm4 he4 hb hCore hCount hG
    (show 1138 ≤ e by omega) (show e < 1198 by omega)
  change E.card = 1 at hE
  change N.card = 3 at hN
  obtain ⟨y, hyE, r, hrN, hrDvd⟩ := (core45_six_large_three_nonseed_requires_eleven_link
    h hS hm4 he4 hb hCore hCount hG hB hE hN).1
  change y ∈ E at hyE
  change r ∈ N at hrN
  have hWS : (∑ p ∈ S, w p) ≤ 1278 :=
    core45_far_six_large_small_binary_weight_le_1278 h hS hm4 he4 hb hCore hAbsent hCount hG
  have hVal : m = (∑ p ∈ S, w p) + (∑ p ∈ N, w p) + 382 :=
    core45_six_large_three_nonseed_exterior_weight h hS hm4 he4 hb hCore hG hN
  have hYSize : 0 < Y ∧ Y + 1 ≤ (2 : ℕ) ^ 3930 := by
    dsimp only [Y]
    rw [he]
    decide +kernel
  have hyDvd : y ∣ Y := (Finset.mem_filter.mp hyE).2
  have hsBound : m / 2 ≤ 3738 := by
    by_cases hPair : ∃ q ∈ N, q ≠ r ∧ (q ∣ y + 1 ∨ q ∣ r + 1)
    · obtain ⟨q, hqN, hqr, hLink⟩ := hPair
      have hyCap : y + 1 ≤ (2 : ℕ) ^ 3930 :=
        (Nat.succ_le_succ (Nat.le_of_dvd hYSize.1 hyDvd)).trans hYSize.2
      have hNW : (∑ p ∈ N, w p) ≤ m / 4 + 3930 + 7 :=
        core45_three_nonseed_weight_of_two_in_eleven_cluster h hS hm4 he4 hb hCore
          hE hN y hyE hyCap r hrN hrDvd q hqN hqr hLink
      omega
    · have hOnly (q : ℕ) (hq : q ∈ N) (hqr : q ≠ r) : ¬ (q ∣ y + 1 ∨ q ∣ r + 1) :=
        fun hLink => hPair ⟨q, hq, hqr, hLink⟩
      have hOther : (∑ p ∈ N.erase r, w p) ≤ m / 2 + 10 :=
        core45_remaining_nonseed_weight_of_isolated_eleven_link h hS hm4 he4 hb hCore hE hN y hyE r hrN hOnly
      have h122 : 122 ∣ 1 + 11 ^ e := by rw [he]; decide +kernel
      obtain ⟨a, ha⟩ := hyDvd.trans (Nat.div_dvd_of_dvd h122)
      have haSeed : a * y = 1 + 11 ^ e := (Nat.mul_comm a y).trans ha.symm
      obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
      have hyP : y ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hyE).1).1).1
      have hyPos : 1 ≤ y := (hP y hyP).1.pos
      have hrWeight : w r ≤ 2068 := by
        by_contra! hHigh
        have hPow : (2 : ℕ) ^ 2069 ∣ r + 1 :=
          (pow_dvd_pow 2 (show 2069 ≤ w r by omega)).trans pow_padicValNat_dvd
        exact eleven_successor_weight_impossible_below_1198 (by omega : 838 ≤ e) (by omega : e < 1198)
          he4 hyPos haSeed hrDvd hPow
      rw [← Finset.sum_erase_add N w hrN] at hVal
      omega
  have hs := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore (show m ≤ 109630 by omega)).1
  have hShort : m / 2 ∈ nearEighteenBinaryHalfIndices.filter (fun s => s ≤ 3738) :=
    List.mem_filter.mpr ⟨hs, decide_eq_true hsBound⟩
  rw [show nearEighteenBinaryHalfIndices.filter (fun s => s ≤ 3738) =
    [2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251] by decide +kernel] at hShort
  exact hShort

#print axioms core45_far_binary_half_mem_at_1138

end OMA.Erdos1052Z11FarBinaryIndexAt1138
