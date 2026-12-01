import Erdos1052Z11CountsThrough1726
import Erdos1052Z11SixLargeSupportCountsOfThreeNonseeds
import Erdos1052Z11ElevenTerminalCapsThrough1726
import Erdos1052Z11ThreeNonseedTerminalWeights

namespace OMA.Erdos1052Z11ThreeNonseedBinaryWindow1726

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeElevenCasesThrough1726 (core45_eleven_cases_through_1726_at_six_large)
open OMA.Erdos1052Z11SixLargeRelativeElevenBound (core45_m_lt_relative_eleven_bound_at_six_large)
open OMA.Erdos1052Z11CountsThrough1726 (core45_exterior_counts_through_1726)
open OMA.Erdos1052Z11SixLargeSupportCountsOfThreeNonseeds (core45_six_large_support_counts_of_three_nonseeds)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1726 (eleven_seed_composite_through_1726)
open OMA.Erdos1052Z11ElevenTerminalCapsThrough1726
  (normalized_eleven_successor_bound_through_1726 eleven_terminal_binary_weight_le_2900_through_1726
    binary_half_lt_4463_of_terminal_budget)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11SixLargeNonseedBudget (core45_six_large_nonseed_budget_of_small_weight)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SuccessorClusterWeight (successor_cluster_weight_le)
open OMA.Erdos1052Z11ThreeNonseedTerminalWeights (three_nonseed_terminal_weight_sum_le_of_caps)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

/-- Three large nonseeds force a binary half-index below 4463 in the window
through eleven exponent 1726. -/
theorem core45_binary_half_lt_4463_of_three_large_nonseeds_through_1726 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 1726) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 → N.card = 3 → padicValNat 2 n / 2 < 4463 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let s := m / 2
  let e := n.factorization 11
  let Y := (1 + 11 ^ e) / 122
  let X := (2 ^ m + 1) / 5
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let W := fun p : ℕ => padicValNat 2 (p + 1)
  let dB := s / 2 + 6
  let loss := m / 3 - (dB + 1)
  change T.card ≤ 18 → G.card ≤ 6 → N.card = 3 → s < 4463
  change m % 4 = 2 at hm4
  intro hCount hG hNCard
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have heCases : e = 1574 ∨ e = 1646 ∨ e = 1658 :=
    core45_eleven_cases_through_1726_at_six_large h hS hm4 he4 hb hCore heHi hCount hG
  have heBound : e ≤ 1658 := by omega
  have hmRel : m < 3 * (455 + 7 * e / 4) :=
    core45_m_lt_relative_eleven_bound_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hsHi : s < 5034 := by omega
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hGate : 12 * (loss + 6) ≤ m := by dsimp only [loss, dB, s]; omega
  have hThreshold : m / 3 - loss = dB + 1 := by dsimp only [loss, dB, s]; omega
  obtain ⟨hPrime, hNext, hNotAbsorb, hBinCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := loss) h hS hm4 he4 hb hCore hGate
  obtain ⟨_, _, hECard⟩ :=
    core45_six_large_support_counts_of_three_nonseeds h hS hm4 he4 hb hCore hCount hG hNCard
  change (G.filter fun p => p ∣ Y).card = 1 at hECard
  obtain ⟨y, hYSet⟩ := Finset.card_eq_one.mp hECard
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp (hYSet.symm ▸ Finset.mem_singleton_self y)
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hLo (z : ℕ) (hz : z ∈ G) : 122 < z :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hz).2
  have hyRaw : y ∣ 1 + 11 ^ e :=
    (eleven_normalized_dvd_iff he4 (hPrime y hyG).1 (hLo y hyG)).1 hyY
  have hyOut : y ∈ G \ N := Finset.mem_sdiff.mpr ⟨hyG, fun hyN =>
    (Finset.mem_filter.mp hyN).2.2 hyRaw⟩
  obtain ⟨_, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  have hyNotB : ¬ y ∣ 2 ^ m + 1 := by
    intro hyB
    have hyX : y ∣ X := (binary_normalized_dvd_iff hm4 (hPrime y hyG).1
      ((by decide : 5 ≤ 122).trans_lt (hLo y hyG))).2 hyB
    exact (hPrime y hyG).1.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hyY).symm hyX
  have hBinary (z : ℕ) (hz : z ∈ G \ N) (hNe : z ≠ y) : z ∣ 2 ^ m + 1 := by
    by_contra hNot
    obtain ⟨hzG, hzN⟩ := Finset.mem_sdiff.mp hz
    have hzRaw : z ∣ 1 + 11 ^ e := by
      by_contra hzNo
      exact hzN (Finset.mem_filter.mpr ⟨hzG, hNot, hzNo⟩)
    have hzY := (eleven_normalized_dvd_iff he4 (hPrime z hzG).1 (hLo z hzG)).2 hzRaw
    exact hNe (Finset.mem_singleton.mp (hYSet ▸ Finset.mem_filter.mpr ⟨hzG, hzY⟩))
  have hCluster : ∀ C ⊆ N, ∀ z ∈ G \ N,
      (∀ p ∈ C, ∃ q ∈ insert z C, p ∣ q + 1) →
      (∑ p ∈ C, W p) ≤ (if z = y then 5730 else s + 2) + C.card := by
    intro C hC z hz hCNext
    have hFresh : z ∉ C := fun hMem => (Finset.mem_sdiff.mp hz).2 (hC hMem)
    have hCP (p : ℕ) (hp : p ∈ C) : p.Prime := (hPrime p (hNG (hC hp))).1
    have hOdd (p : ℕ) (hp : p ∈ C) : Odd p :=
      (hCP p hp).odd_of_ne_two (hPrime p (hNG (hC hp))).2
    have hBound : z + 1 ≤ (2 : ℕ) ^ (if z = y then 5730 else s + 2) := by
      by_cases hEq : z = y
      · subst z
        simp only [if_true]
        have hYPos : 0 < Y := Nat.zero_lt_of_lt (eleven_seed_composite_through_1726 heCases).1
        exact (Nat.add_le_add_right (Nat.le_of_dvd hYPos hyY) 1).trans
          (normalized_eleven_successor_bound_through_1726 heCases)
      · have hZ : z ≤ (2 : ℕ) ^ (s + 1) := hBinCap z (Finset.mem_sdiff.mp hz).1 (hBinary z hz hEq)
        simp only [if_neg hEq]
        have hPos : 0 < (2 : ℕ) ^ (s + 1) := Nat.pow_pos (by decide)
        calc
          _ ≤ (2 : ℕ) ^ (s + 1) + 1 := Nat.add_le_add_right hZ 1
          _ ≤ (2 : ℕ) ^ (s + 1) * 2 := by omega
          _ = _ := (pow_succ 2 (s + 1)).symm
    exact successor_cluster_weight_le hCP hOdd hFresh hCNext hBound
  have hDirect : ∀ p ∈ N, ∀ z ∈ G \ N, p < z → p ∣ z + 1 →
      W p ≤ if z = y then 2900 else dB := by
    intro p hp z hz hpz hpDvd
    by_cases hEq : z = y
    · subst z
      simp only [if_true]
      exact eleven_terminal_binary_weight_le_2900_through_1726 heCases hyY (Or.inl ⟨hpz, hpDvd⟩)
    · simp only [if_neg hEq]
      by_contra! hHigh
      change dB < padicValNat 2 (p + 1) at hHigh
      exact hNotAbsorb p hp (by rw [hThreshold]; exact Nat.succ_le_of_lt hHigh)
        z (Finset.mem_sdiff.mp hz).1 hpDvd (hBinary z hz hEq)
  have hD : dB ≤ 2900 := by dsimp only [dB]; omega
  have hL : s + 2 ≤ 5730 := by omega
  have hTotal := three_nonseed_terminal_weight_sum_le_of_caps
    hNG hNCard hyOut hNext hCluster hDirect hL hD
  obtain ⟨_, _, _, _, _, _, _, hPrefix⟩ :=
    core45_exterior_counts_through_1726 h hS hm4 he4 hb hCore heHi hCount hG
  have hSmall : (∑ p ∈ S, W p) ≤ 570 := (hPrefix hNCard).1
  obtain ⟨_, _, hBudget⟩ := core45_six_large_nonseed_budget_of_small_weight
    h hS hm4 he4 hb hCore hCount hG hyG hyRaw hyNotB hSmall
  change m ≤ 954 + ∑ p ∈ N, W p at hBudget
  have hBound : 2*s ≤ 954 + max (5730+3) (max (5730+2+dB) (max (s+2+2+2900) (2900+2*dB))) := by
    rw [hmEq]
    exact hBudget.trans (Nat.add_le_add_left hTotal _)
  exact binary_half_lt_4463_of_terminal_budget hBound

#print axioms core45_binary_half_lt_4463_of_three_large_nonseeds_through_1726

end OMA.Erdos1052Z11ThreeNonseedBinaryWindow1726
