import Erdos1052Z11FarTwoElevenResidueChecks
import Erdos1052Z11ElevenHalfIndicesThrough20358
import Erdos1052Z11FarThreeQuarterResidue
import Erdos1052Z11ShortDivisorOfCompositeEleven
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTwoElevenResidueClosure

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenHalfIndicesThrough20358
  (elevenHalvesThrough20358 eleven_halves_through_20358_eq)
open OMA.Erdos1052Z11FiveLargeElevenHalfIndexSieve (elevenSurvivors19445)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve (elevenSurvivors61390 mem_elevenSurvivors61390)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_short_divisor_of_composite_eleven)
open OMA.Erdos1052Z11FarThreeQuarterResidue (direct_supplier_correction_with_product_bound)
open OMA.Erdos1052Z11FarTightElevenDirectResidue (least_pos_correction_le_of_dvd_add)
open OMA.Erdos1052Z11FarTwoElevenResidueChecks (far_two_eleven_residue_gap_of_exponent)
open private core45_eleven_half_index_mem_of_lt_38890 from Erdos1052Z11FiveLargeHalfIndexCases

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 50000

/-- The existing small-divisor sieve covers this interval for every core. -/
theorem core45_eleven_half_mem_of_far_two_eleven_window {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 5442 ≤ n.factorization 11) (heHi : n.factorization 11 ≤ 17053) :
    n.factorization 11 / 2 ∈ elevenHalvesThrough20358 := by
  let e := n.factorization 11
  change 5442 ≤ e at heLo
  change e ≤ 17053 at heHi
  have htPrime : (e / 2).Prime := by
    by_contra hComposite
    have heLarge := (core45_short_divisor_of_composite_eleven h hS hm4 he4 hb hCore
      (show e < 122779 by omega) hComposite).1
    change 72962 ≤ e at heLarge
    omega
  have htShort : e / 2 ∈ elevenSurvivors19445 :=
    core45_eleven_half_index_mem_of_lt_38890 h hS hm4 he4 hb hCore
      (show 838 ≤ e by omega) (show e < 38890 by omega) htPrime
  have htLong : e / 2 ∈ elevenSurvivors61390 :=
    mem_elevenSurvivors61390.mpr (Or.inr (Or.inr (Or.inl htShort)))
  apply List.mem_toFinset.mp
  rw [eleven_halves_through_20358_eq]
  exact Finset.mem_filter.mpr ⟨htLong, by omega, by omega⟩

private theorem far_two_eleven_exponent_floor {m e r y : ℕ} (hm : 26530 ≤ m)
    (hrWeight : (2 : ℕ) ^ (m - 7706) ∣ r + 1) (hrBefore : r + 1 ≤ y)
    (hy : y ∣ 1 + 11 ^ e) : 5442 ≤ e := by
  have hrSmall := (pow_dvd_pow (2 : ℕ) (by omega : 18824 ≤ m - 7706)).trans hrWeight
  have hXPos : 0 < (1 : ℕ) + 11 ^ e := by
    rw [Nat.add_comm]
    exact Nat.succ_pos _
  have hFloor : (2 : ℕ) ^ 18824 ≤ 1 + 11 ^ e :=
    ((Nat.le_of_dvd (Nat.succ_pos r) hrSmall).trans hrBefore).trans (Nat.le_of_dvd hXPos hy)
  by_contra! heSmall
  have hHi : (1 : ℕ) + 11 ^ e ≤ 1 + 11 ^ 5441 :=
    Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega : e ≤ 5441)) _
  exact (by decide +kernel : (1 : ℕ) + 11 ^ 5441 < 2 ^ 18824).not_ge (hFloor.trans hHi)

/-- A supplier with the stated binary weight would need a smaller positive correction than the gap. -/
theorem far_two_eleven_direct_supplier_impossible_of_gap {m e r y : ℕ} (hm : 26530 ≤ m)
    (hPow : (11 : ℕ) ^ e ≤ 2 ^ (m + 4) * 11 ^ 3074)
    (hrWeight : (2 : ℕ) ^ (m - 7706) ∣ r + 1) (hrBefore : r + 1 ≤ y)
    (hrDvd : r ∣ y + 1) (hy : y ∣ 1 + 11 ^ e)
    (hGap : (2 : ℕ) ^ 18348 ≤ 2 ^ 18824 - (1 + 11 ^ e) % 2 ^ 18824) : False := by
  have hrSmall := (pow_dvd_pow (2 : ℕ) (by omega : 18824 ≤ m - 7706)).trans hrWeight
  have hXPos : 0 < (1 : ℕ) + 11 ^ e := by
    rw [Nat.add_comm]
    exact Nat.succ_pos _
  obtain ⟨δ, hδ, hδr, hδDvd⟩ := direct_supplier_correction_with_product_bound
    hXPos hy hrBefore hrDvd hrSmall
  let d := m - 7707
  have hDPos : 0 < (2 : ℕ) ^ d := Nat.pow_pos Nat.zero_lt_two
  have hrPower : (2 : ℕ) ^ d * 2 ≤ r + 1 := by
    rw [← Nat.pow_succ, show d.succ = m - 7706 by dsimp [d]; omega]
    exact Nat.le_of_dvd (Nat.succ_pos r) hrWeight
  have hrHalf : (2 : ℕ) ^ d ≤ r := by omega
  have hExpand : (2 : ℕ) ^ (m + 6) = 4 * 2 ^ (m + 4) := by
    rw [show m + 6 = 2 + (m + 4) by omega, Nat.pow_add]
  have hSplit : (2 : ℕ) ^ (m + 6) = 2 ^ d * 2 ^ 7713 := by
    rw [← Nat.pow_add, show m + 6 = d + 7713 by dsimp [d]; omega]
  have hePos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
  have hδProd : (2 : ℕ) ^ d * δ ≤ 2 ^ d * (2 ^ 7713 * 11 ^ 3074) := calc
    _ = δ * 2 ^ d := Nat.mul_comm _ _
    _ ≤ δ * r := Nat.mul_le_mul_left _ hrHalf
    _ ≤ 2 * (1 + 11 ^ e) := hδr
    _ ≤ 4 * 11 ^ e := by omega
    _ ≤ 4 * (2 ^ (m + 4) * 11 ^ 3074) := Nat.mul_le_mul_left _ hPow
    _ = 2 ^ (m + 6) * 11 ^ 3074 := by rw [hExpand, Nat.mul_assoc]
    _ = _ := by rw [hSplit, Nat.mul_assoc]
  have hδLt : δ < (2 : ℕ) ^ 18348 :=
    (Nat.le_of_mul_le_mul_left hδProd hDPos).trans_lt
      (by decide +kernel : (2 : ℕ) ^ 7713 * 11 ^ 3074 < 2 ^ 18348)
  exact hδLt.not_ge (hGap.trans (least_pos_correction_le_of_dvd_add
    (Nat.pow_pos Nat.zero_lt_two) hδ hδDvd))

/-- The verified residue window excludes a direct eleven supplier with these power bounds. -/
theorem core45_far_two_eleven_supplier_impossible {n b r y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hm : 26530 ≤ padicValNat 2 n) (heHi : n.factorization 11 ≤ 17053)
    (hPow : (11 : ℕ) ^ n.factorization 11 ≤ 2 ^ (padicValNat 2 n + 4) * 11 ^ 3074)
    (hrWeight : (2 : ℕ) ^ (padicValNat 2 n - 7706) ∣ r + 1) (hrBefore : r + 1 ≤ y)
    (hrDvd : r ∣ y + 1) (hy : y ∣ 1 + 11 ^ n.factorization 11) : False := by
  have heLo := far_two_eleven_exponent_floor hm hrWeight hrBefore hy
  have ht := core45_eleven_half_mem_of_far_two_eleven_window h hS hm4 he4 hb hCore heLo heHi
  exact far_two_eleven_direct_supplier_impossible_of_gap hm hPow hrWeight hrBefore hrDvd hy
    (far_two_eleven_residue_gap_of_exponent ht he4 heLo heHi)

#print axioms core45_eleven_half_mem_of_far_two_eleven_window
#print axioms far_two_eleven_direct_supplier_impossible_of_gap
#print axioms core45_far_two_eleven_supplier_impossible

end OMA.Erdos1052Z11FarTwoElevenResidueClosure
