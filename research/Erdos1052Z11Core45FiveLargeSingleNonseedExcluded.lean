import Erdos1052Z11Core45FiveLargeSeedWeight
import Erdos1052Z11Core45ElevenPositiveCorrection
import Erdos1052Z11FiveLargeElevenHighBinaryResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45FiveLargeSingleNonseedExcluded

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FiveLargeAtTwentySeedCases (core45_five_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11Core45FiveLargeAtTwentyExponents (core45_five_large_at_twenty_exponents)
open OMA.Erdos1052Z11Core45FiveLargeSeedWeight (core45_five_large_seed_weight_budget)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_at_twenty)
open OMA.Erdos1052Z11Core45ElevenPositiveCorrection (core45_eleven_positive_correction_of_supplier)
open OMA.Erdos1052Z11ElevenSeedPositiveCorrection (positive_correction_not_dvd)
open OMA.Erdos1052Z11FiveLargeElevenHighBinaryResidues (near_five_large_single_nonseed_eleven_residue_of_mem)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

/-- The five-large case with a unique nonseed would require a positive
correction to the eleven power that the binary residue excludes. -/
theorem core45_five_large_at_twenty_single_nonseed_impossible {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 5 → N.card = 1 → False := by
  intro P T G m e N hCount hG hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  let U := S.filter (fun p => p ∣ Y)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨r, hR⟩ := Finset.card_eq_one.mp hN
  have hrN : r ∈ N := hR.symm ▸ Finset.mem_singleton_self r
  have hrG := Finset.mem_of_mem_filter _ hrN
  have hmLow : 5314 ≤ m := by
    have hLow : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    omega
  obtain ⟨hU, hBudget⟩ := core45_five_large_seed_weight_budget h hS hm4 he4 hb hCore hCount hG
  change U.card ≤ 15 at hU
  change m ≤ 379 + (5 - N.card) + (U.card + 150 * (15 - U.card)) + ∑ p ∈ N, w p at hBudget
  rw [hN, hR, Finset.sum_singleton] at hBudget
  have hrWeight : 2681 + 149 * U.card ≤ w r := by omega
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨y, hyG, hyAfter, hSupply⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hrN
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hyP := hGP hyG
  have hrPrime := (hP r (hGP hrG)).1
  have hyPrime := (hP y hyP).1
  have hyNoBinary : ¬ y ∣ 2 ^ m + 1 :=
    high_weight_nonseed_supplier_not_binary hm4 (by omega : 5006 ≤ m) hrPrime.pos hyPrime hSupply
      (show m / 4 + 6 ≤ w r by omega)
  have hyEleven : y ∣ 1 + 11 ^ e := by
    by_contra hn
    have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hyG, hyNoBinary, hn⟩
    have hyEq : y = r := Finset.mem_singleton.mp (hR ▸ hyN)
    omega
  have hyLarge : 122 < y := (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hyG).2
  have hyE : y ∈ E := Finset.mem_filter.mpr ⟨hyG, (eleven_normalized_dvd_iff he4 hyPrime hyLarge).mpr hyEleven⟩
  have hE : E.card = 1 := (core45_five_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG).1
  have hOnly (q : ℕ) (hq : q ∈ G) (hd : q ∣ y + 1) : q = r := by
    obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ := facts hP (supported_eleven (e := e)) hBalance
    have hqP := hGP hq
    obtain ⟨hqPrime, hqTwo⟩ := hP q hqP
    have hq11 := (Finset.mem_filter.mp hqP).2
    have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hq,
      fun hs => hNoBinary q hqPrime hqTwo hq11 hs y hyP hd,
      fun hs => hNoEleven q hqPrime hqTwo hq11 hs y hyP hd⟩
    exact Finset.mem_singleton.mp (hR ▸ hqN)
  have hExp := core45_five_large_at_twenty_exponents h hS hm4 he4 hb hCore hCount hG
  obtain ⟨c, hc, hCap, hDvd⟩ := core45_eleven_positive_correction_of_supplier h hS hm4 he4 hb hCore
    hrG hyE hE hSupply hOnly hExp.1
  have hClear := near_five_large_single_nonseed_eleven_residue_of_mem hExp.2.2.2.2.2 hU
  have heEq : 2 * (e / 2) = e := by omega
  change 11 ^ (2 * (e / 2)) % 2 ^ (2681 + 149 * U.card) + 10 ^ (747 + 45 * U.card) <
    2 ^ (2681 + 149 * U.card) at hClear
  rw [heEq] at hClear
  exact positive_correction_not_dvd hc hCap hClear ((pow_dvd_pow 2 hrWeight).trans hDvd)

#print axioms core45_five_large_at_twenty_single_nonseed_impossible

end OMA.Erdos1052Z11Core45FiveLargeSingleNonseedExcluded
