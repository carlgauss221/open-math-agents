import Erdos1052Z11SixLargeNormalizedElevenChain
import Erdos1052Z11SixLargeNonseedSupplierFacts
import Erdos1052Z11SixLargeRelativeElevenBound
import Erdos1052Z11TwoNonseedSupplierShapes
import Erdos1052Z11GeneralSupplierObstructions
import Erdos1052Z11ShortElevenChainResidue

namespace OMA.Erdos1052Z11NonseedWeightsThrough1954

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_six_large_nonseed_weight_budget_1408)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11SixLargeRelativeElevenBound (core45_m_lt_relative_eleven_bound_at_six_large)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11TwoNonseedSupplierShapes (one_or_two_nonseed_supplier_shapes)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11GeneralSupplierObstructions (two_nonseed_chain_exceeds_bounds)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)

set_option exponentiation.threshold 7000

private theorem eleven_terminal_data {e : ℕ} (he : e = 1906 ∨ e = 1954) :
    let Y := (1 + 11 ^ e) / 122
    0 < Y ∧ Y + 1 ≤ (2 : ℕ) ^ 6760 ∧
      Y ≤ ((2 : ℕ) ^ 3401 - 4) * 2 ^ 3365 ∧ Y % (2 ^ 3401) + 4 * 2 ^ 3365 < 2 ^ 3401 := by
  rcases he with rfl | rfl <;> decide +kernel

/-- A bound on the valuation at a single successor and a bound on the size
of the terminal constrain the binary exponent with one or two large nonseeds. -/
theorem core45_large_nonseed_bounds_of_terminal_caps {n b L A B : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hBinTerminal : padicValNat 2 n / 2 + 1 ≤ L)
    (hBinWeight : padicValNat 2 n / 4 + 6 ≤ A - 1)
    (hMargin : L + 1 ≤ 2 * (A - 1)) (hMod : 5 ≤ (2 : ℕ) ^ A)
    (hY : let Y := (1 + 11 ^ n.factorization 11) / 122
      0 < Y ∧ Y + 1 ≤ (2 : ℕ) ^ L ∧ Y ≤ ((2 : ℕ) ^ A - 4) * B ∧
        Y % (2 ^ A) + 4 * B < 2 ^ A) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 → N.Nonempty ∧
      (N.card = 1 → m ≤ 1408 + (A - 1)) ∧ (N.card = 2 → m ≤ 1408 + 2 * (A - 1)) := by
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
  change T.card ≤ 18 → G.card ≤ 6 → N.Nonempty ∧
    (N.card = 1 → m ≤ 1408 + (A - 1)) ∧ (N.card = 2 → m ≤ 1408 + 2 * (A - 1))
  change m / 2 + 1 ≤ L at hBinTerminal
  change dB ≤ A - 1 at hBinWeight
  intro hCount hG
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  obtain ⟨hYPos, hYCap, hYSize, hYRem⟩ := hY
  change 0 < Y at hYPos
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
  have hTerminalCap {y : ℕ} (hy : y ∈ G \ N) : y ≤ (2 : ℕ) ^ L := by
    have hyG := (Finset.mem_sdiff.mp hy).1
    rcases hSeeds hy with hyB | hyRaw
    · exact (hBinCap y hyG hyB).trans (Nat.pow_le_pow_right Nat.zero_lt_two hBinTerminal)
    · exact (Nat.le_of_dvd hYPos (hNorm hyG hyRaw)).trans ((Nat.le_succ Y).trans hYCap)
  have hDirect {p y : ℕ} (hp : p ∈ N) (hy : y ∈ G \ N)
      (hpy : p < y) (hDvd : p ∣ y + 1) : w p ≤ A - 1 := by
    have hyG := (Finset.mem_sdiff.mp hy).1
    by_contra! hHigh
    rcases hSeeds hy with hyB | hyRaw
    · have hWeight : m / 3 - loss ≤ w p := by
        rw [hThreshold]
        omega
      exact hNotAbsorb p hp hWeight y hyG hDvd hyB
    · have hPow : (2 : ℕ) ^ A ∣ p + 1 :=
        (pow_dvd_pow 2 (by change A ≤ w p; omega)).trans pow_padicValNat_dvd
      exact no_terminal_of_chain_of_residue hMod hPow hYPos hYSize hYRem
        (hNorm hyG hyRaw) (Or.inl ⟨hpy, hDvd⟩)
  refine ⟨hNonempty, ?_⟩
  by_cases hFew : N.card ≤ 2
  · rcases one_or_two_nonseed_supplier_shapes (N := N) (G := G) hNonempty hFew hNext with hOne | hPair
    · obtain ⟨r, hrEq, y, hy, hry, hrDvd⟩ := hOne
      have hr : r ∈ N := hrEq.symm ▸ Finset.mem_singleton_self r
      have hrW := hDirect hr hy hry hrDvd
      have hOne : N.card = 1 := by rw [hrEq, Finset.card_singleton]
      rw [hrEq, Finset.sum_singleton] at hBudget
      exact ⟨fun _ => by omega, fun hTwo => by omega⟩
    · obtain ⟨r, q, hrq, hPairEq, y, hy, hqy, hqyDvd, hRoute⟩ := hPair
      have hr : r ∈ N := hPairEq.symm ▸ Finset.mem_insert_self r _
      have hq : q ∈ N := hPairEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
      have hTwo : N.card = 2 := by rw [hPairEq, Finset.card_pair hrq.ne]
      refine ⟨fun hOne => by omega, fun _ => ?_⟩
      rw [hPairEq, Finset.sum_pair hrq.ne] at hBudget
      by_contra! hmHigh
      have hSum : 2 * (A - 1) < w r + w q := by omega
      rcases hRoute with hrqDvd | ⟨z, hz, hrz, hrzDvd⟩
      · have hPrimeR := hPrime r (Finset.mem_filter.mp hr).1
        have hAbove := two_nonseed_chain_exceeds_bounds (k := L)
          hPrimeR.1 hPrimeR.2 hrqDvd (Nat.succ_le_of_lt hqy) (hMargin.trans_lt hSum)
        exact (not_lt_of_ge (hTerminalCap hy)) hAbove
      · have hrW := hDirect hr hz hrz hrzDvd
        have hqW := hDirect hq hy hqy hqyDvd
        omega
  · exact ⟨fun hOne => (hFew (by omega)).elim, fun hTwo => (hFew hTwo.le).elim⟩

/-- The successor budget at these two exponents forces two large primes
outside both seeds, with a binary exponent bound when there are exactly two. -/
theorem core45_large_nonseed_window_through_1954 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heCases : n.factorization 11 = 1906 ∨ n.factorization 11 = 1954) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 → 2 ≤ N.card ∧ (N.card = 2 → m ≤ 8208) := by
  dsimp only
  intro hCount hG
  have hmRel := core45_m_lt_relative_eleven_bound_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hmHi : padicValNat 2 n < 11622 := by omega
  obtain ⟨hNonempty, hSingle, hDouble⟩ :=
    core45_large_nonseed_bounds_of_terminal_caps (L := 6760) (A := 3401) (B := 2 ^ 3365)
      h hS hm4 he4 hb hCore (by omega) (by omega) (by decide) (by decide +kernel)
      (eleven_terminal_data heCases) hCount hG
  refine ⟨?_, hDouble⟩
  by_contra! hFew
  have hNPos := Finset.one_le_card.mpr hNonempty
  have hmCap := hSingle (by omega)
  have hmLo := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  omega

end OMA.Erdos1052Z11NonseedWeightsThrough1954
