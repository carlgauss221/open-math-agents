import Erdos1052Z11BinaryCasesThrough1726
import Erdos1052Z11CompositeSeedBlocksThrough1726
import Erdos1052Z11ElevenTerminalCapsThrough1726
import Erdos1052Z11SixLargeNormalizedElevenChain
import Erdos1052Z11SixLargeNonseedSupplierFacts
import Erdos1052Z11TwoNonseedSupplierShapes
import Erdos1052Z11GeneralSupplierObstructions

namespace OMA.Erdos1052Z11TwoNonseedBinaryWindow1726

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeElevenCasesThrough1726 (core45_eleven_cases_through_1726_at_six_large)
open OMA.Erdos1052Z11SeedIndexDataThrough1726 (binaryHalvesThrough1726)
open OMA.Erdos1052Z11BinaryCasesThrough1726 (core45_binary_half_mem_through_1726_at_six_large)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1726 (eleven_seed_composite_through_1726)
open OMA.Erdos1052Z11ElevenTerminalCapsThrough1726
  (normalized_eleven_successor_bound_through_1726 eleven_terminal_binary_weight_le_2900_through_1726)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_six_large_nonseed_weight_budget_1408)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11TwoNonseedSupplierShapes (one_or_two_nonseed_supplier_shapes)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11GeneralSupplierObstructions (two_nonseed_chain_exceeds_bounds)

set_option exponentiation.threshold 6000

/-- With two large primes outside both seeds, the successor weights exclude
binary half-indices from 3733 upward in this eleven-exponent window. -/
theorem core45_binary_half_lt_3733_of_two_large_nonseeds_through_1726 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 1726) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ padicValNat 2 n + 1) ∧
      (¬ p ∣ 1 + 11 ^ n.factorization 11))
    T.card ≤ 18 → G.card ≤ 6 → N.card = 2 → padicValNat 2 n / 2 < 3733 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let w := fun p : ℕ => padicValNat 2 (p + 1)
  let dB := m / 4 + 6
  let loss := m / 3 - (dB + 1)
  change T.card ≤ 18 → G.card ≤ 6 → N.card = 2 → m / 2 < 3733
  intro hCount hG hNCard
  by_contra! hsLo
  have hmLo : 7466 ≤ m := by omega
  have hsMem : m / 2 ∈ binaryHalvesThrough1726 :=
    core45_binary_half_mem_through_1726_at_six_large h hS hm4 he4 hb hCore heHi hCount hG
  have hsChecked : binaryHalvesThrough1726.all (fun s => decide (s < 5034)) = true := by
    decide +kernel
  have hsHi : m / 2 < 5034 := of_decide_eq_true (List.all_eq_true.mp hsChecked _ hsMem)
  have heCases : e = 1574 ∨ e = 1646 ∨ e = 1658 :=
    core45_eleven_cases_through_1726_at_six_large h hS hm4 he4 hb hCore heHi hCount hG
  have hYPos : 0 < Y := Nat.zero_lt_of_lt (eleven_seed_composite_through_1726 heCases).1
  have hYCap : Y ≤ (2 : ℕ) ^ 5730 :=
    (Nat.le_succ Y).trans (normalized_eleven_successor_bound_through_1726 heCases)
  have hGate : 12 * (loss + 6) ≤ m := by dsimp only [loss, dB]; omega
  have hThreshold : m / 3 - loss = dB + 1 := by dsimp only [loss, dB]; omega
  obtain ⟨hPrime, hNext, hNotAbsorb, hBinCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := loss) h hS hm4 he4 hb hCore hGate
  obtain ⟨_, _, _, hNonempty, _, hBudget⟩ :=
    core45_six_large_nonseed_weight_budget_1408 h hS hm4 he4 hb hCore hCount hG
  change m ≤ 1408 + ∑ p ∈ N, w p at hBudget
  have hSeeds {y : ℕ} (hy : y ∈ G \ N) : y ∣ 2 ^ m + 1 ∨ y ∣ 1 + 11 ^ e := by
    by_contra! hNone
    obtain ⟨hyG, hyN⟩ := Finset.mem_sdiff.mp hy
    exact hyN (Finset.mem_filter.mpr ⟨hyG, hNone.1, hNone.2⟩)
  have hNorm {y : ℕ} (hy : y ∈ G) (hyRaw : y ∣ 1 + 11 ^ e) : y ∣ Y := by
    have hyLo : 122 < y :=
      (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hy).2
    exact (eleven_normalized_dvd_iff he4 (hPrime y hy).1 hyLo).2 hyRaw
  have hTerminalCap {y : ℕ} (hy : y ∈ G \ N) : y ≤ (2 : ℕ) ^ 5730 := by
    have hyG := (Finset.mem_sdiff.mp hy).1
    rcases hSeeds hy with hyB | hyRaw
    · exact (hBinCap y hyG hyB).trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    · exact (Nat.le_of_dvd hYPos (hNorm hyG hyRaw)).trans hYCap
  have hDirect {p y : ℕ} (hp : p ∈ N) (hy : y ∈ G \ N)
      (hpy : p < y) (hDvd : p ∣ y + 1) : w p ≤ 2900 := by
    have hyG := (Finset.mem_sdiff.mp hy).1
    rcases hSeeds hy with hyB | hyRaw
    · by_contra! hHigh
      have hWeight : m / 3 - loss ≤ w p := by
        rw [hThreshold]
        dsimp only [dB]
        omega
      exact hNotAbsorb p hp hWeight y hyG hDvd hyB
    · exact eleven_terminal_binary_weight_le_2900_through_1726 heCases (hNorm hyG hyRaw)
        (Or.inl ⟨hpy, hDvd⟩)
  rcases one_or_two_nonseed_supplier_shapes (N := N) (G := G) hNonempty hNCard.le hNext with hOne | hPair
  · obtain ⟨r, hrEq, _⟩ := hOne
    simp only [hrEq, Finset.card_singleton] at hNCard
    omega
  · obtain ⟨r, q, hrq, hPairEq, y, hy, hqy, hqyDvd, hRoute⟩ := hPair
    have hr : r ∈ N := hPairEq.symm ▸ Finset.mem_insert_self r _
    have hq : q ∈ N := hPairEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    rw [hPairEq, Finset.sum_pair hrq.ne] at hBudget
    rcases hRoute with hrqDvd | ⟨z, hz, hrz, hrzDvd⟩
    · have hPrimeR := hPrime r (Finset.mem_filter.mp hr).1
      have hAbove := two_nonseed_chain_exceeds_bounds (k := 5730)
        hPrimeR.1 hPrimeR.2 hrqDvd (Nat.succ_le_of_lt hqy)
        (by change 5730 + 1 < w r + w q; omega)
      exact (not_lt_of_ge (hTerminalCap hy)) hAbove
    · have hrW := hDirect hr hz hrz hrzDvd
      have hqW := hDirect hq hy hqy hqyDvd
      omega

end OMA.Erdos1052Z11TwoNonseedBinaryWindow1726
