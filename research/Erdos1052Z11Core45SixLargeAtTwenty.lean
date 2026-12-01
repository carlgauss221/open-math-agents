import Erdos1052Z11Core45FiveLargeSingleNonseedExcluded
import Erdos1052Z11Core45FiveLargeTwoNonseedLinks
import Erdos1052Z11FiveLargeElevenJointCofactor
import Erdos1052Z11Core45FiveLargeAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SixLargeAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FiveLargeAtTwenty (core45_five_large_at_twenty)
open OMA.Erdos1052Z11Core45FiveLargeAtTwentySeedCases (core45_five_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11Core45FiveLargeAtTwentyExponents (core45_five_large_at_twenty_exponents)
open OMA.Erdos1052Z11Core45FiveLargeSeedWeight (core45_five_large_seed_weight_budget)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45FiveLargeSingleNonseedExcluded (core45_five_large_at_twenty_single_nonseed_impossible)
open OMA.Erdos1052Z11Core45FiveLargeTwoNonseedLinks (core45_five_large_two_nonseed_links)
open OMA.Erdos1052Z11Core45ElevenPositiveCorrection (core45_eleven_seed_and_successor_cofactors)
open OMA.Erdos1052Z11ElevenSeedPositiveCorrection
  (eleven_seed_positive_correction_at_scale positive_correction_not_dvd)
open OMA.Erdos1052Z11FiveLargeElevenJointCofactor (core45_five_large_eleven_joint_cofactor_le_343)
open OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues (near_five_large_two_nonseeds_eleven_residue_of_mem)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-- Either 45-prime core requires at least six primes above `10^45` if
there are at most twenty exterior simple primes. -/
theorem core45_six_large_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → 6 ≤ G.card := by
  intro P T G hCount
  have hFive : 5 ≤ G.card := core45_five_large_at_twenty h hS hm4 he4 hb hCore hCount
  by_contra! hFew
  have hG : G.card = 5 := by omega
  let m := padicValNat 2 n
  let e := n.factorization 11
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let U := S.filter (fun p => p ∣ Y)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨hE, hCase⟩ := core45_five_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change E.card = 1 at hE
  rcases hCase with ⟨_, hN⟩ | ⟨hB, hN, _⟩
  · exact core45_five_large_at_twenty_single_nonseed_impossible h hS hm4 he4 hb hCore hCount hG hN
  change N.card = 2 at hN
  obtain ⟨p, hpB, q, hqN, r, hrN, y, hyE, p', hp'B, hpp', hqr, hBPair, hNPair, hESingle,
    hqDvd, hqWeight, hrWeight, hCombined, hrAfter, hrDvd, hOnlyP, hOnlyY, hNoneP', hAllLinks⟩ :=
    core45_five_large_two_nonseed_links h hS hm4 he4 hb hCore hCount hG hN
  have hrG := Finset.mem_of_mem_filter _ hrN
  obtain ⟨j, D, hDF, hUD, hSeed, hSucc⟩ :=
    core45_eleven_seed_and_successor_cofactors h hS hm4 he4 hb hCore hrG hyE hE hrDvd hOnlyY
  have hDSource (q : ℕ) (hq : q ∈ D) : q ∣ y + 1 := by
    rw [hSucc]
    exact (Finset.dvd_prod_of_mem id hq).mul_left _
  have hExp := core45_five_large_at_twenty_exponents h hS hm4 he4 hb hCore hCount hG
  have hIndex := (List.mem_filter.mp hExp.2.2.2.1).1
  have hUDCap := core45_five_large_eleven_joint_cofactor_le_343 h hS hm4 he4 hb hCore hCount hG hB hIndex
    hp'B hNoneP' hyE hExp.1 hDF hDSource hUD.symm
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hUPos : 0 < ∏ p ∈ U, p := by
    apply Finset.prod_pos
    intro p hp
    have hpS := Finset.mem_of_mem_filter _ hp
    exact (hP p (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hpS)).1).1.pos
  have hUProd : (∏ p ∈ U, p) ≤ 10 ^ (45 * U.card) := calc
    _ ≤ ∏ _p ∈ U, (10 : ℕ) ^ 45 :=
      Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hp)).2
    _ = _ := by rw [Finset.prod_const, ← pow_mul]
  have hyG := Finset.mem_of_mem_filter _ hyE
  have hyTwo : 2 ≤ y := (by decide : (2 : ℕ) ≤ 10 ^ 45).trans (Finset.mem_filter.mp hyG).2.le
  obtain ⟨c, hc, hCap, hDvd⟩ := eleven_seed_positive_correction_at_scale (k := U.card) (l := 343)
    hyTwo hUPos hUProd hUDCap hSeed hSucc (w := w r) pow_padicValNat_dvd
  obtain ⟨hU, hBudget⟩ := core45_five_large_seed_weight_budget h hS hm4 he4 hb hCore hCount hG
  change U.card ≤ 15 at hU
  change m ≤ 379 + (5 - N.card) + (U.card + 150 * (15 - U.card)) + ∑ p ∈ N, w p at hBudget
  change N = {q, r} at hNPair
  rw [hN, hNPair, Finset.sum_pair hqr] at hBudget
  have hmLow : 5314 ≤ m := by
    have hLow : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    omega
  change w q ≤ m / 4 + 5 at hqWeight
  have hrHeavy : 1349 + 149 * U.card ≤ w r := by omega
  have hClear := near_five_large_two_nonseeds_eleven_residue_of_mem hExp.2.2.2.2.2 hU
  change e % 4 = 2 at he4
  have heEq : 2 * (e / 2) = e := by omega
  change 11 ^ (2 * (e / 2)) % 2 ^ (1349 + 149 * U.card) + 10 ^ (348 + 45 * U.card) <
    2 ^ (1349 + 149 * U.card) at hClear
  rw [heEq] at hClear
  exact positive_correction_not_dvd hc hCap hClear ((pow_dvd_pow 2 hrHeavy).trans hDvd)

#print axioms core45_six_large_at_twenty

end OMA.Erdos1052Z11Core45SixLargeAtTwenty
