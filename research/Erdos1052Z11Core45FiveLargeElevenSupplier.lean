import Erdos1052Z11Core45FiveLargeAtTwentyExponents
import Erdos1052Z11SixLargeNonseedSupplierFacts
import Erdos1052Z11HighWeightNonseedSuppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45FiveLargeElevenSupplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FiveLargeAtTwentyExponents (core45_five_large_at_twenty_exponents)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11GeneralSupplierObstructions (two_nonseed_chain_exceeds_bounds)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private small_successor_sum_le from Erdos1052Z11FiveLargeAtTwentyExponentBounds
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 3000

/-- With two large nonseeds, a binary supplier for one forces the other
to have a large binary successor valuation and a direct eleven supplier. -/
theorem core45_five_large_eleven_supplier_of_binary_witness {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 5 → E.card = 1 → N.card = 2 →
      (∃ p ∈ B, ∃ q ∈ N, q ∣ p + 1 ∧ w q ≤ m / 4 + 5) →
      ∃ p ∈ B, ∃ q ∈ N, q ∣ p + 1 ∧ w q ≤ m / 4 + 5 ∧
        ∃ r ∈ N, r ≠ q ∧ N = {q, r} ∧ m - m / 4 - 2222 ≤ w r ∧
          m - 2217 ≤ w q + w r ∧
          ∃ y ∈ E, E = {y} ∧ r + 1 ≤ y ∧ r ∣ y + 1 := by
  intro P T G m e B E N w hCount hG hE hN hWitness
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime ∧ p ≠ 2 := hP p (hTP (hGT hp))
  have hSumCard : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSCard : S.card ≤ 15 := by omega
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 548 :=
    (core45_five_large_at_twenty_exponents h hS hm4 he4 hb hCore hCount hG).1
  have hSmall : (∑ p ∈ S, w p) ≤ 1835 :=
    small_successor_sum_le hSCard
      (fun p hp => (hP p (hTP (Finset.mem_of_mem_filter _ hp))).1.pos)
      hSProd (by decide +kernel)
  have hSeedWeight (p : ℕ) (hp : p ∈ G \ N) : w p = 1 := by
    obtain ⟨hpG, hpOut⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpPrime, hpTwo⟩ := hPrimeG p hpG
    by_cases hpBinary : p ∣ 2 ^ m + 1
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpBinary
    have hpEleven : p ∣ 1 + 11 ^ e := by
      by_contra hNoEleven
      exact hpOut (Finset.mem_filter.mpr ⟨hpG, hpBinary, hNoEleven⟩)
    exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
      (by simpa only [Nat.add_comm] using hpEleven)
  have hSeedCard : (G \ N).card = 3 := by
    rw [Finset.card_sdiff_of_subset hNG, hG, hN]
  have hSeedTotal : (∑ p ∈ G \ N, w p) = 3 := calc
    _ = ∑ _p ∈ G \ N, (1 : ℕ) := Finset.sum_congr rfl hSeedWeight
    _ = _ := by simp [hSeedCard]
  have hSumSplit : (∑ p ∈ S, w p) + ∑ p ∈ G, w p = ∑ p ∈ T, w p := by
    simpa only [S, G, not_le] using
      Finset.sum_filter_add_sum_filter_not T (fun p => p ≤ (10 : ℕ) ^ 45) w
  have hGSum : (∑ p ∈ G, w p) = 3 + ∑ p ∈ N, w p := by
    rw [← Finset.sum_sdiff (f := w) hNG, hSeedTotal]
  have hVal : m = (∑ p ∈ T, w p) + 379 :=
    exterior_binary_weight hP hBalance hm4 he4 hb hCP
  rw [← hSumSplit, hGSum] at hVal
  obtain ⟨p, hpB, q, hqN, hqDvd, hqWeight⟩ := hWitness
  have hEraseCard : (N.erase q).card = 1 := by
    rw [Finset.card_erase_of_mem hqN, hN]
  obtain ⟨r, hErase⟩ := Finset.card_eq_one.mp hEraseCard
  have hrErase : r ∈ N.erase q := hErase.symm ▸ Finset.mem_singleton_self r
  obtain ⟨hrq, hrN⟩ := Finset.mem_erase.mp hrErase
  have hNPair : N = {q, r} := by rw [← hErase, Finset.insert_erase hqN]
  rw [hNPair, Finset.sum_pair hrq.symm] at hVal
  have hCombined : m - 2217 ≤ w q + w r := by omega
  have hrWeight : m - m / 4 - 2222 ≤ w r := by omega
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hmLo : 5314 ≤ m := by omega
  have hrHeavy : m / 4 + 6 ≤ w r := by omega
  obtain ⟨_, hNext, _, hBinCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 0) h hS hm4 he4 hb hCore
      (by change 12 * (0 + 6) ≤ m; omega)
  obtain ⟨y, hyG, hrAfter, hrDvd⟩ := hNext r hrN
  change y ∈ G at hyG
  obtain ⟨hrPrime, hrTwo⟩ := hPrimeG r (hNG hrN)
  have hyNoBinary : ¬ y ∣ 2 ^ m + 1 :=
    high_weight_nonseed_supplier_not_binary hm4 (by omega) hrPrime.pos
      (hPrimeG y hyG).1 hrDvd hrHeavy
  by_cases hySeed : y ∣ 1 + 11 ^ e
  · have hyLarge : 122 < y := (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hyG).2
    have hyE : y ∈ E := Finset.mem_filter.mpr
      ⟨hyG, (eleven_normalized_dvd_iff he4 (hPrimeG y hyG).1 hyLarge).mpr hySeed⟩
    have hESingle : E = {y} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hyE) (by simp [hE])).symm
    exact ⟨p, hpB, q, hqN, hqDvd, hqWeight, r, hrN, hrq, hNPair, hrWeight, hCombined,
      y, hyE, hESingle, hrAfter, hrDvd⟩
  have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hyG, hyNoBinary, hySeed⟩
  have hyq : y = q := by
    rcases Finset.mem_insert.mp (hNPair ▸ hyN) with hEq | hEq
    · exact hEq
    · have hyEq := Finset.mem_singleton.mp hEq
      omega
  subst y
  have hpG := hBG hpB
  obtain ⟨hpPrime, hpTwo⟩ := hPrimeG p hpG
  obtain ⟨hqPrime, hqTwo⟩ := hPrimeG q (hNG hqN)
  have hqTwice := two_mul_le hqPrime hqTwo hpPrime hpTwo hqDvd
  have hqAfter : q + 1 ≤ p := by
    have hqLo := hqPrime.two_le
    omega
  have hpRaw : p ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hpB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hChain : (2 : ℕ) ^ (m / 2 + 1) < p :=
    two_nonseed_chain_exceeds_bounds hrPrime hrTwo hrDvd hqAfter (by
      change m / 2 + 1 + 1 < w r + w q
      omega)
  exact ((hBinCap p hpG hpRaw).not_gt hChain).elim

#print axioms core45_five_large_eleven_supplier_of_binary_witness

end OMA.Erdos1052Z11Core45FiveLargeElevenSupplier
