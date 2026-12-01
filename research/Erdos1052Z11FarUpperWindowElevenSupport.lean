import Erdos1052Z11FarTwoNonseedOneElevenCap
import Erdos1052Z11FarThreeNonseedHighShapes
import Erdos1052Z11FarTwoNonseedPrefixSupplier
import Erdos1052Z11FarOneNonseedSupplier
import Erdos1052Z11FarThreePrefixResidue
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarUpperWindowElevenSupport
open scoped BigOperators

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarThreeNonseedHighShapes
  (core45_far_at_most_two_large_nonseeds core45_far_single_large_eleven_false_of_high_catalog)
open OMA.Erdos1052Z11FarTwoNonseedOneElevenCap (core45_far_eleven_le_18878_of_two_nonseed_eleven_supplier)
open OMA.Erdos1052Z11FarTwoNonseedPrefixSupplier (core45_far_two_nonseed_prefix_eleven_supplier)
open OMA.Erdos1052Z11FarOneNonseedSupplier (core45_far_one_nonseed_eleven_supplier)
open OMA.Erdos1052Z11FarThreePrefixResidue (no_far_three_prefix_eleven_direct_supplier)
open OMA.Erdos1052Z11FarMiddleBinaryCatalog
  (farMiddleBinaryHalfIndices core45_far_binary_half_mem_at_26530)
open OMA.Erdos1052Z11ElevenHalfPrimesBelow15369
  (elevenHalfPrimesBelow15369 core45_eleven_half_prime_mem_below_15369)
open OMA.Erdos1052Z11ElevenHalfIndicesThrough20358
  (elevenHalvesThrough20358 eleven_halves_through_20358_eq)
open OMA.Erdos1052Z11FarThreeNonseedElevenCatalog (farThreeNonseedElevenHalves)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (elevenSurvivors61390 mem_elevenSurvivors61390)
open OMA.Erdos1052Z11FarSingleLargeElevenWeight (core45_far_single_large_eleven_cofactor)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarMiddleElevenSingle (core45_far_eleven_support_pos)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarThreeNonseedWeightBudget (core45_far_binary_weight_after_large_nonseeds)
open private core45_eleven_half_index_mem_of_lt_38890 from Erdos1052Z11FiveLargeHalfIndexCases

set_option maxRecDepth 17000
set_option maxHeartbeats 8800000
set_option exponentiation.threshold 30000

private theorem one_large_eleven_false_of_supplier {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → B.card ≤ 5 → E.card = 1 →
      (∃ r ∈ N, ∃ y ∈ E, r + 1 ≤ y ∧ r ∣ y + 1 ∧ m - 7706 ≤ padicValNat 2 (r + 1) ∧
        (N.erase r).card ≤ 1 ∧ ∀ s ∈ N.erase r, s < 10 ^ 1928) → False := by
  intro P T G m e B E N hCount hm hB hE hSupplier
  obtain ⟨r, hrN, y, hyE, hrBefore, hrDvd, hrWeight, hTail, hSmall⟩ := hSupplier
  change e % 4 = 2 at he4
  let t := e / 2
  have heEq : 2 * t = e := by dsimp only [t]; omega
  obtain ⟨heHi, htPrime⟩ := core45_far_eleven_le_18878_of_two_nonseed_eleven_supplier
    h hS hm4 he4 hb hCore hAbsent hCount hm hB hE
    ⟨r, hrN, y, hyE, by omega, hrDvd, hTail, hSmall⟩
  obtain ⟨_, _, _, hFactor, _⟩ :=
    core45_far_single_large_eleven_cofactor h hS hm4 he4 hb hCore hAbsent hCount hE hyE
  have hy : y ∣ 1 + 11 ^ e := by rw [hFactor]; exact dvd_mul_left _ _
  have hrPow : (2 : ℕ) ^ (m - 7706) ∣ r + 1 :=
    (pow_dvd_pow 2 hrWeight).trans pow_padicValNat_dvd
  have heLo : 5414 ≤ e := by
    by_contra! hLo
    have hBound : (2 : ℕ) ^ 18824 ≤ 1 + 11 ^ e := calc
      _ ≤ 2 ^ (m - 7706) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      _ ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos _) hrPow
      _ ≤ y := hrBefore
      _ ≤ _ := Nat.le_of_dvd (by positivity) hy
    have hGap : 1 + 11 ^ e < (2 : ℕ) ^ 18824 := calc
      _ ≤ 1 + 11 ^ 5413 := Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) 1
      _ < _ := by decide +kernel
    exact hGap.not_ge hBound
  have heFloor : 8258 ≤ e := by
    by_contra! hFloor
    have htMem : t ∈ elevenHalfPrimesBelow15369 :=
      core45_eleven_half_prime_mem_below_15369 h hS hm4 he4 hb hCore (by omega) htPrime
    have htGap : elevenHalfPrimesBelow15369.all
        (fun t => decide (t ≤ 4111 ∨ 4129 ≤ t)) = true := by decide +kernel
    have htBound := of_decide_eq_true (List.all_eq_true.mp htGap t htMem)
    have hs := (core45_far_binary_half_mem_at_26530 h hS hm4 he4 hb hCore hAbsent hCount hm).2
    have hsCheck : farMiddleBinaryHalfIndices.all (fun s => decide (13337 ≤ s)) = true := by
      decide +kernel
    have hsLo := of_decide_eq_true (List.all_eq_true.mp hsCheck _ hs)
    change 13337 ≤ m / 2 at hsLo
    have hRawSmall : 1 + 11 ^ e < (2 : ℕ) ^ (m + 1790) := calc
      _ ≤ 1 + 11 ^ 8222 := Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) 1
      _ < 2 ^ 28464 := by decide +kernel
      _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    exact no_far_three_prefix_eleven_direct_supplier htMem
      (show 2707 ≤ t by omega) (show t ≤ 7249 by omega) hm
      (by simpa only [heEq] using hRawSmall) (by simpa only [heEq] using hy) hrBefore hrDvd
      ((pow_dvd_pow 2 (by omega : m - 12364 ≤ m - 7706)).trans hrPow)
  have htShort := core45_eleven_half_index_mem_of_lt_38890 h hS hm4 he4 hb hCore
    (show 838 ≤ e by omega) (show e < 38890 by omega) htPrime
  have htLong : t ∈ elevenSurvivors61390 :=
    mem_elevenSurvivors61390.mpr (Or.inr (Or.inr (Or.inl htShort)))
  have htOld : t ∈ elevenHalvesThrough20358 := by
    apply List.mem_toFinset.mp
    rw [eleven_halves_through_20358_eq]
    exact Finset.mem_filter.mpr ⟨htLong, by omega, by omega⟩
  have ht : t ∈ farThreeNonseedElevenHalves :=
    List.mem_filter.mpr ⟨htOld, decide_eq_true ⟨by omega, by omega⟩⟩
  exact core45_far_single_large_eleven_false_of_high_catalog h hS hm4 he4 hb hCore hAbsent
    hCount hE htPrime ht

/-- Both far profiles in the upper binary window need at least two large
exterior prime factors of the normalized eleven seed. -/
theorem core45_far_two_large_eleven_of_26530_le {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 18 → 26530 ≤ m → 2 ≤ E.card := by
  intro P T G m e E hCount hm
  by_contra! hTooFew
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  have hNUpper : N.card ≤ 2 :=
    core45_far_at_most_two_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount hm
  have hEPos : 0 < E.card := core45_far_eleven_support_pos h hS hm4 he4 hb hCore hAbsent hCount
  have hE : E.card = 1 := by omega
  have hBudget := core45_far_binary_weight_after_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount
  have hNPos : 0 < N.card := by
    by_contra! hZero
    have hEmpty := Finset.card_eq_zero.mp (show N.card = 0 by omega)
    change m ≤ 1304 + ∑ p ∈ N, padicValNat 2 (p + 1) at hBudget
    rw [hEmpty, Finset.sum_empty] at hBudget
    omega
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime := by
    have hpT := (Finset.mem_filter.mp hp).1
    have hpP := (Finset.mem_sdiff.mp hpT).1
    exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPart, hBE, hBN, hEN⟩ := large_seed_support_partition hPrime hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  have hCounts := congrArg Finset.card hPart
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
    Finset.card_union_of_disjoint hBE] at hCounts
  change G.card = B.card + E.card + N.card at hCounts
  have hSeven : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  apply one_large_eleven_false_of_supplier h hS hm4 he4 hb hCore hAbsent
    hCount hm (show B.card ≤ 5 by omega) hE
  have hCases : N.card = 1 ∨ N.card = 2 := by omega
  rcases hCases with hOne | hTwo
  · obtain ⟨r, hrN, y, hyE, hrBefore, hrDvd, hrWeight, hErase⟩ :=
      core45_far_one_nonseed_eleven_supplier h hS hm4 he4 hb hCore hAbsent hCount hm hOne
    change N.erase r = ∅ at hErase
    refine ⟨r, hrN, y, hyE, hrBefore, hrDvd, by omega, ?_, ?_⟩
    · change (N.erase r).card ≤ 1
      rw [hErase, Finset.card_empty]
      decide
    · intro p hp
      change p ∈ N.erase r at hp
      rw [hErase] at hp
      exact (Finset.notMem_empty _ hp).elim
  · obtain ⟨r, hrN, y, hyE, hrBefore, hrDvd, hrWeight, U, _, _, hUCut, _, s, hs, hPair, _, _⟩ :=
      core45_far_two_nonseed_prefix_eleven_supplier h hS hm4 he4 hb hCore hAbsent hCount hm hTwo
    refine ⟨r, hrN, y, hyE, hrBefore, hrDvd, hrWeight, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hrN, hTwo]
    · intro p hp
      obtain ⟨hpNe, hpN⟩ := Finset.mem_erase.mp hp
      have hpPair : p ∈ ({r, s} : Finset ℕ) := hPair ▸ hpN
      have hpS := Finset.mem_singleton.mp ((Finset.mem_insert.mp hpPair).resolve_left hpNe)
      exact hpS ▸ hUCut s (Finset.mem_inter.mp hs).2

#print axioms core45_far_two_large_eleven_of_26530_le

end OMA.Erdos1052Z11FarUpperWindowElevenSupport
