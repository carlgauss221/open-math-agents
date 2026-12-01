import Erdos1052Z11SixLargeElevenCasesBelow1294
import Erdos1052Z11TwoNonseedSupplierShapes
import Erdos1052Z11DoubleSupplierResidues
import Erdos1052Z11DistinctDoubleSupplierResidues
import Erdos1052Z11EarlyTwoNonseedResidueChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeSupportThrough1294

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeElevenCasesBelow1294 (core45_eleven_cases_below_1294_at_six_large)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_six_large_nonseed_weight_budget_1408)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11GeneralSupplierObstructions (two_nonseed_chain_exceeds_bounds)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open OMA.Erdos1052Z11SixLargeElevenSupplier (ShortSuccessorChain)
open OMA.Erdos1052Z11TwoNonseedSupplierShapes (one_or_two_nonseed_supplier_shapes)
open OMA.Erdos1052Z11EarlyTwoNonseedResidueChecks (early_two_nonseed_exponent_caps)
open OMA.Erdos1052Z11DoubleSupplierResidues (no_double_supplier_of_residues)
open OMA.Erdos1052Z11DistinctDoubleSupplierResidues (no_distinct_double_supplier_of_residues)
open OMA.Erdos1052Z11SixLargeSupportCountsOfThreeNonseeds (core45_six_large_support_counts_of_three_nonseeds)
open private eleven_residue_at_exponent from Erdos1052Z11SixLargeRelativeElevenBound

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 4600

private theorem early_two_nonseed_extended_residues {e : ℕ}
    (he : e = 1138 ∨ e = 1214 ∨ e = 1294) :
    let Y : ℕ := (1 + 11 ^ e) / 122
    64 * Y ≤ 2 ^ (3468 + 1010) ∧
      2 ^ 1010 < Y % 2 ^ 1200 ∧ Y % 2 ^ 1200 + 2 ^ 1010 < 2 ^ 1200 := by
  rcases he with rfl | rfl | rfl <;> decide +kernel

/-- The same two-supplier residue obstructions apply with a small-weight
budget and a separate exclusion of mixed binary and eleven suppliers. -/
theorem core45_three_large_nonseeds_of_mixed_bound_through1294 {n b M : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heCases : n.factorization 11 = 1138 ∨ n.factorization 11 = 1214 ∨
      n.factorization 11 = 1294) (hOffset : M ≤ 1846)
    (hMargin : M + 3468 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ padicValNat 2 n + 1) ∧
      (¬ p ∣ 1 + 11 ^ n.factorization 11))
    N.Nonempty → N.card ≤ 3 →
      padicValNat 2 n ≤ M + (∑ p ∈ N, padicValNat 2 (p + 1)) →
      ((∑ p ∈ N, padicValNat 2 (p + 1)) ≤ padicValNat 2 n / 4 + 2254 → False) →
      N.card = 3 := by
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
  change N.Nonempty → N.card ≤ 3 → m ≤ M + (∑ p ∈ N, w p) →
    ((∑ p ∈ N, w p) ≤ m / 4 + 2254 → False) → N.card = 3
  change e = 1138 ∨ e = 1214 ∨ e = 1294 at heCases
  change M + 3468 ≤ m at hMargin
  intro hNonempty hNCard hBudget hMixed
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hGate : 12 * (loss + 6) ≤ m := by dsimp only [loss, dB]; omega
  have hThreshold : m / 3 - loss = dB + 1 := by dsimp only [loss, dB]; omega
  obtain ⟨hPrime, hNext, hNotAbsorb, hBinCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := loss) h hS hm4 he4 hb hCore hGate
  by_contra hThree
  have hTwo : N.card ≤ 2 := by omega
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hOdd (p : ℕ) (hp : p ∈ N) : Odd p :=
    (hPrime p (hNG hp)).1.odd_of_ne_two (hPrime p (hNG hp)).2
  have hSeeds {y : ℕ} (hy : y ∈ G \ N) : y ∣ 2 ^ m + 1 ∨ y ∣ 1 + 11 ^ e := by
    by_contra! hNone
    obtain ⟨hyG, hyN⟩ := Finset.mem_sdiff.mp hy
    exact hyN (Finset.mem_filter.mpr ⟨hyG, hNone.1, hNone.2⟩)
  have hNorm {y : ℕ} (hy : y ∈ G) (hyRaw : y ∣ 1 + 11 ^ e) : y ∣ Y := by
    have hyLo : 122 < y :=
      (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hy).2
    exact (eleven_normalized_dvd_iff he4 (hPrime y hy).1 hyLo).2 hyRaw
  have hBWeight {p y : ℕ} (hp : p ∈ N) (hy : y ∈ G) (hyB : y ∣ 2 ^ m + 1)
      (hDvd : p ∣ y + 1) : w p ≤ dB := by
    by_contra! hHigh
    exact hNotAbsorb p hp (by rw [hThreshold]; exact Nat.succ_le_of_lt hHigh) y hy hDvd hyB
  obtain ⟨heLo, heEnd, heExp⟩ := early_two_nonseed_exponent_caps heCases
  obtain ⟨hMod, hYPos, hYBound, hYRem⟩ := eleven_residue_at_exponent heLo heEnd he4
  have hYWeight {p y : ℕ} (hy : y ∣ Y) (hPath : ShortSuccessorChain p y) :
      w p ≤ 2248 := by
    by_contra! hHigh
    have hExp : 7 * e / 4 - 15 ≤ padicValNat 2 (p + 1) := by
      change 2248 < padicValNat 2 (p + 1) at hHigh
      omega
    have hPow : (2 : ℕ) ^ (7 * e / 4 - 15) ∣ p + 1 :=
      (pow_dvd_pow 2 hExp).trans pow_padicValNat_dvd
    exact no_terminal_of_chain_of_residue hMod hPow hYPos hYBound hYRem hy hPath
  obtain ⟨hScale, hResLo, hResHi⟩ := early_two_nonseed_extended_residues heCases
  have hWeightData (r q : ℕ) (hSum : 3468 ≤ w r + w q)
      (hr : w r ≤ 2248) (hq : w q ≤ 2248) :
      1200 ≤ w r ∧ 1200 ≤ w q ∧
        64 * Y ≤ (2 : ℕ) ^ (w r + w q) * 2 ^ 1010 := by
    refine ⟨by omega, by omega, hScale.trans ?_⟩
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two hSum)
  have hNoCommon {r q y : ℕ} (hr : r ∈ N) (hq : q ∈ N) (hy : y ∈ G)
      (hyY : y ∣ Y) (hSum : 3468 ≤ w r + w q)
      (hrW : w r ≤ 2248) (hqW : w q ≤ 2248)
      (hShape : r * q ∣ y + 1 ∨ (r ∣ q + 1 ∧ q ∣ y + 1)) : False := by
    obtain ⟨hrLo, hqLo, hSize⟩ := hWeightData r q hSum hrW hqW
    have hSize16 : 16 * Y ≤ (2 : ℕ) ^ (w r + w q) * 2 ^ 1010 := by omega
    exact no_double_supplier_of_residues hrLo hqLo (by decide) (hOdd r hr) (hOdd q hq)
      pow_padicValNat_dvd pow_padicValNat_dvd hyY (hPrime y hy).1.pos
      hSize16 hResLo hResHi hShape
  have hNoDistinct {r q y z : ℕ} (hr : r ∈ N) (hq : q ∈ N) (hy : y ∈ G) (hz : z ∈ G)
      (hzy : z ≠ y) (hyY : y ∣ Y) (hzY : z ∣ Y)
      (hSum : 3468 ≤ w r + w q) (hrW : w r ≤ 2248) (hqW : w q ≤ 2248)
      (hrz : r ∣ z + 1) (hqy : q ∣ y + 1) : False := by
    obtain ⟨hrLo, hqLo, hSize⟩ := hWeightData r q hSum hrW hqW
    have hCoprime : z.Coprime y := (Nat.coprime_primes (hPrime z hz).1 (hPrime y hy).1).2 hzy
    exact no_distinct_double_supplier_of_residues hrLo hqLo (by decide) (hOdd r hr) (hOdd q hq)
      pow_padicValNat_dvd pow_padicValNat_dvd (hPrime z hz).1.pos (hPrime y hy).1.pos
      (hCoprime.mul_dvd_of_dvd_of_dvd hzY hyY) hSize hResLo hResHi hrz hqy
  rcases one_or_two_nonseed_supplier_shapes (N := N) (G := G) hNonempty hTwo hNext with hOne | hPair
  · obtain ⟨r, hrEq, y, hy, hry, hrDvd⟩ := hOne
    have hr : r ∈ N := hrEq.symm ▸ Finset.mem_singleton_self r
    rw [hrEq, Finset.sum_singleton] at hBudget
    have hyG := (Finset.mem_sdiff.mp hy).1
    rcases hSeeds hy with hyB | hyRaw
    · have hrW := hBWeight hr hyG hyB hrDvd
      dsimp only [dB] at hrW
      omega
    · have hrW := hYWeight (hNorm hyG hyRaw) (Or.inl ⟨hry, hrDvd⟩)
      omega
  · obtain ⟨r, q, hrq, hPairEq, y, hy, hqy, hqyDvd, hRoute⟩ := hPair
    have hr : r ∈ N := hPairEq.symm ▸ Finset.mem_insert_self r _
    have hq : q ∈ N := hPairEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have hyG := (Finset.mem_sdiff.mp hy).1
    rw [hPairEq, Finset.sum_pair hrq.ne] at hBudget hMixed
    have hSum : 3468 ≤ w r + w q := by omega
    rcases hRoute with hrqDvd | ⟨z, hz, hrz, hrzDvd⟩
    · have hyRaw : y ∣ 1 + 11 ^ e := (hSeeds hy).resolve_left fun hyB => by
        have hAbove := two_nonseed_chain_exceeds_bounds
          (hPrime r (hNG hr)).1 (hPrime r (hNG hr)).2 hrqDvd hqy (k := m / 2 + 1)
          (by change m / 2 + 1 + 1 < w r + w q; omega)
        exact (hBinCap y hyG hyB).not_gt hAbove
      have hyY := hNorm hyG hyRaw
      have hrW := hYWeight hyY (Or.inr (Or.inl ⟨q, hrq, hqy, hrqDvd, hqyDvd⟩))
      have hqW := hYWeight hyY (Or.inl ⟨hqy, hqyDvd⟩)
      exact hNoCommon hr hq hyG hyY hSum hrW hqW (Or.inr ⟨hrqDvd, hqyDvd⟩)
    · have hzG := (Finset.mem_sdiff.mp hz).1
      rcases hSeeds hy with hyB | hyRaw
      · have hqW := hBWeight hq hyG hyB hqyDvd
        dsimp only [dB] at hqW
        rcases hSeeds hz with hzB | hzRaw
        · have hrW := hBWeight hr hzG hzB hrzDvd
          dsimp only [dB] at hrW
          omega
        · have hrW := hYWeight (hNorm hzG hzRaw) (Or.inl ⟨hrz, hrzDvd⟩)
          exact hMixed (by omega)
      · have hyY := hNorm hyG hyRaw
        have hqW := hYWeight hyY (Or.inl ⟨hqy, hqyDvd⟩)
        rcases hSeeds hz with hzB | hzRaw
        · have hrW := hBWeight hr hzG hzB hrzDvd
          dsimp only [dB] at hrW
          exact hMixed (by omega)
        · have hzY := hNorm hzG hzRaw
          have hrW := hYWeight hzY (Or.inl ⟨hrz, hrzDvd⟩)
          by_cases hzy : z = y
          · subst z
            have hCoprime : r.Coprime q :=
              (Nat.coprime_primes (hPrime r (hNG hr)).1 (hPrime q (hNG hq)).1).2 hrq.ne
            exact hNoCommon hr hq hyG hyY hSum hrW hqW
              (Or.inl (hCoprime.mul_dvd_of_dvd_of_dvd hrzDvd hqyDvd))
          · exact hNoDistinct hr hq hyG hzG hzy hyY hzY hSum hrW hqW hrzDvd hqyDvd

/-- The same two-supplier obstructions apply whenever the total binary
weight outside the large nonseeds fits the given budget. -/
theorem core45_three_large_nonseeds_of_weight_budget_through1294 {n b M : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heCases : n.factorization 11 = 1138 ∨ n.factorization 11 = 1214 ∨
      n.factorization 11 = 1294) (hOffset : M ≤ 1662)
    (hMargin : M + 3598 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ padicValNat 2 n + 1) ∧
      (¬ p ∣ 1 + 11 ^ n.factorization 11))
    N.Nonempty → N.card ≤ 3 →
      padicValNat 2 n ≤ M + (∑ p ∈ N, padicValNat 2 (p + 1)) → N.card = 3 := by
  intro P T G N hNonempty hNCard hBudget
  exact core45_three_large_nonseeds_of_mixed_bound_through1294 (M := M)
    h hS hm4 he4 hb hCore heCases (hOffset.trans (by decide)) (by omega)
    hNonempty hNCard hBudget (by
      intro hSum
      change (∑ p ∈ N, padicValNat 2 (p + 1)) ≤ padicValNat 2 n / 4 + 2254 at hSum
      omega)

/-- A count of at most two nonseed primes is incompatible with the
two-prime successor residue at every eleven exponent through 1294. -/
theorem core45_three_large_nonseeds_through_1294 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 1294) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ padicValNat 2 n + 1) ∧
      (¬ p ∣ 1 + 11 ^ n.factorization 11))
    T.card ≤ 18 → G.card ≤ 6 → N.card = 3 := by
  dsimp only
  intro hCount hG
  have heCases : n.factorization 11 = 1138 ∨ n.factorization 11 = 1214 ∨
      n.factorization 11 = 1294 := by
    by_cases he : n.factorization 11 = 1294
    · exact Or.inr (Or.inr he)
    · have hCases := core45_eleven_cases_below_1294_at_six_large
        h hS hm4 he4 hb hCore hCount hG (by omega)
      exact hCases.imp_right Or.inl
  obtain ⟨_, _, _, hNonempty, hNCard, hBudget⟩ :=
    core45_six_large_nonseed_weight_budget_1408 h hS hm4 he4 hb hCore hCount hG
  exact core45_three_large_nonseeds_of_weight_budget_through1294 (M := 1408)
    h hS hm4 he4 hb hCore heCases (by decide)
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
    hNonempty hNCard hBudget

/-- Within the same window the six primes above 10^45 have exactly two
binary-seed primes, one eleven-seed prime and three nonseed primes. -/
theorem core45_six_large_support_through_1294 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 1294) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 → G.card = 6 ∧ B.card = 2 ∧ E.card = 1 ∧ N.card = 3 := by
  dsimp only
  intro hCount hG
  have hThree := core45_three_large_nonseeds_through_1294 h hS hm4 he4 hb hCore heHi hCount hG
  obtain ⟨hAll, hB, hSingle⟩ :=
    core45_six_large_support_counts_of_three_nonseeds h hS hm4 he4 hb hCore hCount hG hThree
  exact ⟨hAll, hB, hSingle, hThree⟩

#print axioms core45_three_large_nonseeds_of_mixed_bound_through1294
#print axioms core45_three_large_nonseeds_of_weight_budget_through1294
#print axioms core45_three_large_nonseeds_through_1294
#print axioms core45_six_large_support_through_1294

end OMA.Erdos1052Z11SixLargeSupportThrough1294
