import Erdos1052Z11Core45SixLargeMiddleElevenCases
import Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
import Erdos1052Z11Core45LowElevenRemainingNonseedWeight
import Erdos1052Z11Core45LowElevenLinkedBinaryCases
import Erdos1052Z11ElevenSuccessorPairAt1138
import Erdos1052Z11ElevenSuccessorChainAt1138
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryWeightAt1138

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeMiddleElevenCases (core45_six_large_middle_eleven_cases)
open OMA.Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
  (core45_six_large_three_nonseed_requires_eleven_link)
open OMA.Erdos1052Z11Core45LowElevenThreeNonseeds (core45_three_nonseed_remaining_supplier_cases)
open OMA.Erdos1052Z11Core45LowElevenLinkedBinaryCases (core45_six_large_three_nonseed_exterior_weight)
open OMA.Erdos1052Z11Core45LowElevenRemainingNonseedWeight
  (core45_remaining_nonseed_weight_of_isolated_eleven_link)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45ElevenSuccessorAt1138
  (core45_eleven_cofactor_at_1138 core45_eleven_successor_weight_lt_1961_at_1138)
open OMA.Erdos1052Z11ElevenSuccessorPairAt1138 (core45_eleven_two_direct_successors_weight_lt_2947_at_1138)
open OMA.Erdos1052Z11ElevenSuccessorChainAt1138 (eleven_seed_successor_chain_impossible_1138)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 5000

private theorem eleven_cluster_weight_at_1138 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 1138) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ n.factorization 11)
    E.card = 1 → N.card = 3 → ∀ y ∈ E, ∀ r ∈ N, r ∣ y + 1 →
      ∀ q ∈ N, q ≠ r → (q ∣ y + 1 ∨ q ∣ r + 1) →
      (∑ p ∈ N, padicValNat 2 (p + 1)) ≤ m / 4 + 2957 := by
  intro P T G m Y E N hE hN y hyE r hrN hrDvd q hqN hqr hLink
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨_, _, _, hyCap⟩ := core45_eleven_cofactor_at_1138 h hS hm4 he4 hb hCore he hE y hyE
  rcases core45_three_nonseed_remaining_supplier_cases h hS hm4 he4 hb hCore
    hE hN y hyE hyCap r hrN hrDvd q hqN hqr hLink with hSmall |
    ⟨x, _, _, _, hxr, hxq, hTriple, _, _, hxW, _⟩
  · change (∑ p ∈ N, w p) ≤ 3866 + 3 at hSmall
    have hsLo : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    change (∑ p ∈ N, w p) ≤ m / 4 + 2957
    omega
  · obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
    have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have hNP (p : ℕ) (hp : p ∈ N) : p.Prime ∧ p ≠ 2 := hP p (hGP (Finset.mem_of_mem_filter _ hp))
    have hPair : w r + w q < 2953 := by
      rcases hLink with hDirect | hChain
      · exact (core45_eleven_two_direct_successors_weight_lt_2947_at_1138
          h hS hm4 he4 hb hCore he hE y hyE (hNP r hrN).1 (hNP q hqN).1
          hqr.symm hrDvd hDirect).trans_le (by decide)
      · by_contra! hHeavy
        have hyDvd : y ∣ (1 + 11 ^ 1138) / 122 := by
          have hyY : y ∣ Y := (Finset.mem_filter.mp hyE).2
          simpa only [Y, he] using hyY
        have hyPos := (hP y (hGP (Finset.mem_of_mem_filter _ hyE))).1.pos
        exact eleven_seed_successor_chain_impossible_1138 hHeavy hyPos hyDvd (hNP r hrN).1.pos
          ((hNP q hqN).1.odd_of_ne_two (hNP q hqN).2) hrDvd hChain
          pow_padicValNat_dvd pow_padicValNat_dvd
    change N = {r, q, x} at hTriple
    have hrFresh : r ∉ ({q, x} : Finset ℕ) := by simp [hqr.symm, hxr.symm]
    change (∑ p ∈ N, w p) ≤ m / 4 + 2957
    rw [hTriple, Finset.sum_insert hrFresh, Finset.sum_pair hxq.symm]
    change w x ≤ m / 4 + 5 at hxW
    omega

/-- The small binary weight determines a bound for the half-index at
eleven exponent 1138. Two related nonseeds in the eleven cluster give
the stronger inequality. -/
theorem core45_binary_half_caps_at_1138_of_small_weight {n b M : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let s := m / 2
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → e = 1138 → (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ M →
      s ≤ M + 2352 ∧
        (∀ y ∈ E, ∀ r ∈ N, r ∣ y + 1 → ∀ q ∈ N, q ≠ r → (q ∣ y + 1 ∨ q ∣ r + 1) →
          3 * s + 1 ≤ 2 * (M + 3339)) := by
  intro P T S G m s e E N hCount hG he hW
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e = 1138 at he
  change (∑ p ∈ S, w p) ≤ M at hW
  have hs : s = m / 2 := rfl
  obtain ⟨hB, hE, hN, _⟩ := core45_six_large_middle_eleven_cases h hS hm4 he4 hb hCore
    hCount hG (show 1138 ≤ e by omega) (show e < 1198 by omega)
  have hBalance : m = (∑ p ∈ S, w p) + (∑ p ∈ N, w p) + 382 :=
    core45_six_large_three_nonseed_exterior_weight h hS hm4 he4 hb hCore hG hN
  have hCluster (y : ℕ) (hy : y ∈ E) (r : ℕ) (hr : r ∈ N) (hrDvd : r ∣ y + 1)
      (q : ℕ) (hq : q ∈ N) (hqr : q ≠ r) (hLink : q ∣ y + 1 ∨ q ∣ r + 1) :
      3 * s + 1 ≤ 2 * (M + 3339) := by
    have hNWeight : (∑ p ∈ N, w p) ≤ m / 4 + 2957 :=
      eleven_cluster_weight_at_1138 h hS hm4 he4 hb hCore he hE hN y hy r hr hrDvd q hq hqr hLink
    omega
  refine ⟨?_, hCluster⟩
  obtain ⟨y, hyE, r, hrN, hrDvd⟩ := (core45_six_large_three_nonseed_requires_eleven_link
    h hS hm4 he4 hb hCore hCount hG hB hE hN).1
  change y ∈ E at hyE
  change r ∈ N at hrN
  by_cases hPair : ∃ q ∈ N, q ≠ r ∧ (q ∣ y + 1 ∨ q ∣ r + 1)
  · obtain ⟨q, hq, hqr, hLink⟩ := hPair
    have hBound := hCluster y hyE r hrN hrDvd q hq hqr hLink
    omega
  · have hOnly (q : ℕ) (hq : q ∈ N) (hqr : q ≠ r) : ¬ (q ∣ y + 1 ∨ q ∣ r + 1) :=
      fun hLink => hPair ⟨q, hq, hqr, hLink⟩
    have hOther : (∑ p ∈ N.erase r, w p) ≤ s + 10 :=
      core45_remaining_nonseed_weight_of_isolated_eleven_link h hS hm4 he4 hb hCore hE hN y hyE r hrN hOnly
    have hrWeight : w r < 1961 :=
      core45_eleven_successor_weight_lt_1961_at_1138 h hS hm4 he4 hb hCore he hE y hyE hrDvd
    rw [← Finset.sum_erase_add N w hrN] at hBalance
    omega

#print axioms core45_binary_half_caps_at_1138_of_small_weight

end OMA.Erdos1052Z11BinaryWeightAt1138
