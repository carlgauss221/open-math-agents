import Erdos1052Z11NearExcludeEarlyEleven
import Erdos1052Z11FarEarlyElevenTailData
import Erdos1052Z11FarEarlyElevenPairChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarEarlyElevenRefinedPairs

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeEarlyElevenSupport (core45_early_eleven_large_support_profile)
open OMA.Erdos1052Z11FarEarlyElevenTailData (core45_far_early_eleven_tail_data)
open OMA.Erdos1052Z11FarEarlyElevenPairChecks
  (earlyElevenRootCap farEarlyElevenIndices farEarlyBinaryIndices farEarlyElevenSurvivingPairs
    far_early_eleven_pair_checks)
open OMA.Erdos1052Z11EarlyElevenBinaryIndices (core45_early_binary_indices_at_six_large)
open OMA.Erdos1052Z11SixLargeRelativeElevenBound (core45_m_lt_relative_eleven_bound_at_six_large)
open OMA.Erdos1052Z11NearExcludeEarlyEleven (core45_near_eleven_gt_1034_at_six_large)
open OMA.Erdos1052Z11SuccessorClusterWeight (successor_cluster_weight_le)
open OMA.Erdos1052Z11ThreeNonseedTerminalWeights (three_nonseed_terminal_weight_sum_le_of_caps)
open OMA.Erdos1052Z11SixLargeNonseedBudget (core45_six_large_nonseed_budget_of_small_weight)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open private eleven_residue_at_exponent from Erdos1052Z11SixLargeRelativeElevenBound

set_option maxRecDepth 17000
set_option maxHeartbeats 9000000

/-- The far profiles in the early eleven window have thirteen remaining
pairs of eleven exponent and binary half-index. -/
theorem core45_far_early_eleven_refined_pairs_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (heHi : n.factorization 11 ≤ 1034) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 →
      (n.factorization 11, padicValNat 2 n / 2) ∈ farEarlyElevenSurvivingPairs := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let W := fun p : ℕ => padicValNat 2 (p + 1)
  let LY := earlyElevenRootCap e
  let LB := s + 2
  let dY := 7 * e / 4 - 16
  let dB := s / 2 + 6
  let loss := m / 3 - (dB + 1)
  let smallCap := if s = 3041 then 718 else 570
  change T.card ≤ 18 → G.card ≤ 6 → (e, s) ∈ farEarlyElevenSurvivingPairs
  intro hCount hG
  obtain ⟨heMem, _, _, _, hNCard⟩ :=
    core45_early_eleven_large_support_profile h hS hm4 he4 hb hCore heHi hCount hG
  change N.card = 3 at hNCard
  have heIndices : e ∈ farEarlyElevenIndices := heMem
  have hsIndices : s ∈ farEarlyBinaryIndices :=
    core45_early_binary_indices_at_six_large h hS hm4 he4 hb hCore hCount hG heHi
  have hmEq : 2 * s = m := by dsimp only [s, m]; omega
  have hRel : 2 * s < 3 * (455 + 7 * e / 4) := by
    rw [hmEq]
    exact core45_m_lt_relative_eleven_bound_at_six_large h hS hm4 he4 hb hCore hCount hG
  obtain ⟨hL, hD, hFinish⟩ := far_early_eleven_pair_checks heIndices hsIndices hRel
  obtain ⟨y, hyG, hyY, hyUnique, hyCap, hSmallWeight⟩ :=
    core45_far_early_eleven_tail_data h hS hm4 he4 hb hCore hAbsent heHi hCount hG
  have hIndexMin : ∀ x ∈ farEarlyBinaryIndices, 2557 ≤ x := by decide +kernel
  have hmLo : 5114 ≤ m := by have := hIndexMin s hsIndices; omega
  have hGate : 12 * (loss + 6) ≤ m := by dsimp only [loss, dB, s]; omega
  have hThreshold : m / 3 - loss = dB + 1 := by dsimp only [loss, dB, s]; omega
  obtain ⟨hPrime, hNext, hNotAbsorb, hBinCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := loss) h hS hm4 he4 hb hCore hGate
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
        (∑ p ∈ C, W p) ≤ (if z = y then LY else LB) + C.card := by
    intro C hC z hz hCNext
    have hCFresh : z ∉ C := fun hMem => (Finset.mem_sdiff.mp hz).2 (hC hMem)
    have hCPrime (p : ℕ) (hp : p ∈ C) : p.Prime := (hPrime p (hNG (hC hp))).1
    have hCOdd (p : ℕ) (hp : p ∈ C) : Odd p :=
      (hCPrime p hp).odd_of_ne_two (hPrime p (hNG (hC hp))).2
    have hPower : z + 1 ≤ (2 : ℕ) ^ (if z = y then LY else LB) := by
      by_cases hEq : z = y
      · subst z
        simpa using hyCap
      · have hzBound : z ≤ (2 : ℕ) ^ (s + 1) :=
          hBinCap z (Finset.mem_sdiff.mp hz).1 (hBinary z hz hEq)
        have hPositive : 0 < (2 : ℕ) ^ (s + 1) := Nat.pow_pos (by decide)
        simp only [if_neg hEq]
        change z + 1 ≤ (2 : ℕ) ^ (s + 2)
        calc
          _ ≤ (2 : ℕ) ^ (s + 1) + 1 := Nat.add_le_add_right hzBound 1
          _ ≤ (2 : ℕ) ^ (s + 1) * 2 := by omega
          _ = _ := (pow_succ 2 (s + 1)).symm
    exact successor_cluster_weight_le hCPrime hCOdd hCFresh hCNext hPower
  have hDirect : ∀ p ∈ N, ∀ z ∈ G \ N, p < z → p ∣ z + 1 →
      W p ≤ if z = y then dY else dB := by
    intro p hp z hz hpz hpDvd
    by_cases hEq : z = y
    · subst z
      simp only [if_true]
      by_contra! hpCap
      have hIndexFloor : ∀ a ∈ farEarlyElevenIndices, 838 ≤ a := by decide +kernel
      have heLo : 838 ≤ e := hIndexFloor e heIndices
      have heEnd : e < 5154 := by change e ≤ 1034 at heHi; omega
      obtain ⟨hM, hYPos, hYBound, hYResidue⟩ := eleven_residue_at_exponent heLo heEnd he4
      have hpPow : (2 : ℕ) ^ (7 * e / 4 - 15) ∣ p + 1 := by
        change dY < padicValNat 2 (p + 1) at hpCap
        have hPower : 7 * e / 4 - 15 ≤ padicValNat 2 (p + 1) := by dsimp only [dY] at hpCap; omega
        exact (pow_dvd_pow 2 hPower).trans pow_padicValNat_dvd
      exact no_terminal_of_chain_of_residue hM hpPow hYPos hYBound hYResidue hyY (Or.inl ⟨hpz, hpDvd⟩)
    · simp only [if_neg hEq]
      by_contra! hpCap
      change dB < padicValNat 2 (p + 1) at hpCap
      exact hNotAbsorb p hp (by omega : m / 3 - loss ≤ padicValNat 2 (p + 1))
        z (Finset.mem_sdiff.mp hz).1 hpDvd (hBinary z hz hEq)
  have hTotal := three_nonseed_terminal_weight_sum_le_of_caps hNG hNCard hyOut hNext hCluster hDirect hL hD
  obtain ⟨_, _, hBudget⟩ := core45_six_large_nonseed_budget_of_small_weight (B := smallCap) (y := y)
    h hS hm4 he4 hb hCore hCount hG hyG hyRaw hyNotB hSmallWeight
  change m ≤ (379 + smallCap + 5) + ∑ p ∈ N, W p at hBudget
  apply hFinish
  change 2 * s ≤ 379 + smallCap + 5 + max (LY + 3) (max (LY + 2 + dB) (max (LB + 2 + dY) (dY + 2 * dB)))
  rw [hmEq]
  exact hBudget.trans (Nat.add_le_add_left hTotal _)

/-- The close and far refinements together give a higher lower bound on the
eleven exponent throughout the six-large window. -/
theorem core45_eleven_ge_898_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 898 ≤ n.factorization 11 := by
  dsimp only
  intro hCount hG
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    have hLate := core45_near_eleven_gt_1034_at_six_large h hS hm4 he4 hb hCore hc hcD hCount hG
    omega
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hClose ⟨c, hc, hcD⟩
    by_contra! he
    have hPair := core45_far_early_eleven_refined_pairs_at_six_large
      h hS hm4 he4 hb hCore hAbsent (by omega) hCount hG
    have hLower : ∀ p ∈ farEarlyElevenSurvivingPairs, 898 ≤ p.1 := by decide +kernel
    have hGe := hLower (n.factorization 11, padicValNat 2 n / 2) hPair
    exact (not_le_of_gt he) hGe

#print axioms core45_far_early_eleven_refined_pairs_at_six_large
#print axioms core45_eleven_ge_898_at_six_large

end OMA.Erdos1052Z11FarEarlyElevenRefinedPairs
