import Erdos1052Z11NearEarlyElevenOnlyPair
import Erdos1052Z11NearEarlyPairTailData
import Erdos1052Z11SuccessorClusterWeight
import Erdos1052Z11ThreeNonseedTerminalWeights
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExcludeEarlyEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEarlyElevenOnlyPair (core45_near_only_early_eleven_pair_at_six_large)
open OMA.Erdos1052Z11SixLargeEarlyElevenSupport (core45_early_eleven_large_support_profile)
open OMA.Erdos1052Z11NearEarlyPairTailData (core45_near_early_pair_tail_data)
open OMA.Erdos1052Z11SuccessorClusterWeight (successor_cluster_weight_le)
open OMA.Erdos1052Z11ThreeNonseedTerminalWeights (three_nonseed_terminal_weight_sum_le)
open OMA.Erdos1052Z11SixLargeNonseedBudget (core45_six_large_nonseed_budget_of_small_weight)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open private eleven_residue_at_exponent from Erdos1052Z11SixLargeRelativeElevenBound

set_option maxRecDepth 17000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 3600

/-- In a close profile, at most eighteen exterior simple primes and six
above `10 ^ 45` exclude the early eleven exponent window. -/
theorem core45_near_eleven_gt_1034_at_six_large {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 1034 < n.factorization 11 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let W := fun p : ℕ => padicValNat 2 (p + 1)
  change T.card ≤ 18 → G.card ≤ 6 → 1034 < e
  intro hCount hG
  by_contra! heHi
  obtain ⟨heEq, hmHalf⟩ :=
    core45_near_only_early_eleven_pair_at_six_large h hS hm4 he4 hb hCore hc hcD heHi hCount hG
  change e = 1006 at heEq
  change m / 2 = 3041 at hmHalf
  change m % 4 = 2 at hm4
  have hmEq : m = 6082 := by omega
  obtain ⟨_, _, _, _, hNCard⟩ :=
    core45_early_eleven_large_support_profile h hS hm4 he4 hb hCore heHi hCount hG
  change N.card = 3 at hNCard
  obtain ⟨y, hyG, hyY, hyUnique, hyCap, hSmallWeight⟩ :=
    core45_near_early_pair_tail_data h hS hm4 he4 hb hCore hc hcD hmEq heEq hCount hG
  have hGate : 12 * (500 + 6) ≤ m := by omega
  obtain ⟨hPrime, hNext, hNotAbsorb, hBinCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 500) h hS hm4 he4 hb hCore hGate
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hLo (z : ℕ) (hz : z ∈ G) : 122 < z :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hz).2
  have hyRaw : y ∣ 1 + 11 ^ e := (eleven_normalized_dvd_iff he4 (hPrime y hyG).1 (hLo y hyG)).1 hyY
  have hyOut : y ∈ G \ N := Finset.mem_sdiff.mpr ⟨hyG, fun hyN => (Finset.mem_filter.mp hyN).2.2 hyRaw⟩
  obtain ⟨_, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  have hyNotB : ¬ y ∣ 2 ^ m + 1 := by
    intro hDvd
    have hSmall : 5 < y := (by decide : (5 : ℕ) ≤ 122).trans_lt (hLo y hyG)
    have hyX : y ∣ X := (binary_normalized_dvd_iff hm4 (hPrime y hyG).1 hSmall).2 hDvd
    exact (hPrime y hyG).1.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hyY).symm hyX
  have hBinary (z : ℕ) (hz : z ∈ G \ N) (hNe : z ≠ y) : z ∣ 2 ^ m + 1 := by
    by_contra hNeitherBinary
    obtain ⟨hzG, hzN⟩ := Finset.mem_sdiff.mp hz
    have hzE : z ∣ 1 + 11 ^ e := by
      by_contra hzOutsideEleven
      exact hzN (Finset.mem_filter.mpr ⟨hzG, hNeitherBinary, hzOutsideEleven⟩)
    have hzY := (eleven_normalized_dvd_iff he4 (hPrime z hzG).1 (hLo z hzG)).2 hzE
    exact hNe (hyUnique z hzG hzY)
  have hCluster : ∀ C ⊆ N, ∀ z ∈ G \ N,
      (∀ p ∈ C, ∃ q ∈ insert z C, p ∣ q + 1) →
        (∑ p ∈ C, W p) ≤ (if z = y then 3411 else 3043) + C.card := by
    intro C hC z hz hCNext
    have hCFresh : z ∉ C := fun hMem => (Finset.mem_sdiff.mp hz).2 (hC hMem)
    have hCPrime (p : ℕ) (hp : p ∈ C) : p.Prime := (hPrime p (hNG (hC hp))).1
    have hCOdd (p : ℕ) (hp : p ∈ C) : Odd p :=
      (hCPrime p hp).odd_of_ne_two (hPrime p (hNG (hC hp))).2
    have hPower : z + 1 ≤ (2 : ℕ) ^ (if z = y then 3411 else 3043) := by
      by_cases hEq : z = y
      · subst z
        simpa using hyCap
      · have hzBound : z ≤ (2 : ℕ) ^ (m / 2 + 1) :=
          hBinCap z (Finset.mem_sdiff.mp hz).1 (hBinary z hz hEq)
        rw [hmEq] at hzBound
        simp only [if_neg hEq]
        exact (Nat.add_le_add_right hzBound 1).trans (by decide +kernel)
    exact successor_cluster_weight_le hCPrime hCOdd hCFresh hCNext hPower
  have hDirect : ∀ p ∈ N, ∀ z ∈ G \ N, p < z → p ∣ z + 1 →
      W p ≤ if z = y then 1744 else 1526 := by
    intro p hp z hz hpz hpDvd
    by_cases hEq : z = y
    · subst z
      simp only [if_true]
      by_contra! hpCap
      obtain ⟨hM, hYPos, hYBound, hYResidue⟩ :=
        eleven_residue_at_exponent (by omega : 838 ≤ e) (by omega) he4
      have hpPow : (2 : ℕ) ^ (7 * e / 4 - 15) ∣ p + 1 := by
        change 1744 < padicValNat 2 (p + 1) at hpCap
        exact (pow_dvd_pow 2 (by omega : 7 * e / 4 - 15 ≤ padicValNat 2 (p + 1))).trans
          pow_padicValNat_dvd
      exact no_terminal_of_chain_of_residue hM hpPow hYPos hYBound hYResidue hyY (Or.inl ⟨hpz, hpDvd⟩)
    · simp only [if_neg hEq]
      by_contra! hpCap
      change 1526 < padicValNat 2 (p + 1) at hpCap
      exact hNotAbsorb p hp (by omega : m / 3 - 500 ≤ padicValNat 2 (p + 1))
        z (Finset.mem_sdiff.mp hz).1 hpDvd (hBinary z hz hEq)
  have hTotal := three_nonseed_terminal_weight_sum_le hNG hNCard hyOut hNext hCluster hDirect
  obtain ⟨_, _, hBudget⟩ := core45_six_large_nonseed_budget_of_small_weight (B := 728) (y := y)
    h hS hm4 he4 hb hCore hCount hG hyG hyRaw hyNotB hSmallWeight
  change m ≤ 1112 + ∑ p ∈ N, W p at hBudget
  omega

#print axioms core45_near_eleven_gt_1034_at_six_large

end OMA.Erdos1052Z11NearExcludeEarlyEleven
