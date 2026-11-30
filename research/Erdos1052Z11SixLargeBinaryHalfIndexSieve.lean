import Erdos1052Z11SixLargeHalfPrime
import Erdos1052Z11SixLargeBinaryBound
import Erdos1052Z11FiveLargeBinaryHalfIndexCases
import Erdos1052Z11BinaryHalfIndex14203Rows1
import Erdos1052Z11BinaryHalfIndex14203Rows2
import Erdos1052Z11BinaryHalfIndex14203Rows3
import Erdos1052Z11BinaryHalfIndex14203Rows4
import Erdos1052Z11BinaryHalfIndex14203Rows5

namespace OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve
  (binarySliceCheckFor binary_slice_cases_of_checked_for binarySurvivors9751
    binary_half_index_survives_or_has_small_divisor)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11SixLargeHalfPrime (core45_binary_half_prime_at_six_large)
open OMA.Erdos1052Z11SixLargeBinaryBound
  (core45_m_lt_28406_at_six_large core45_far_m_lt_28086_at_six_large)

set_option maxRecDepth 22000
set_option maxHeartbeats 8000000

/-- Surviving binary half-indices under the binary exponent bound. -/
def binarySurvivors14203 : Finset ℕ :=
  binarySurvivors9751 ∪ additionalBinarySurvivors14203.toFinset

/-- The same catalog with the tighter bound for the far profiles. -/
def farBinarySurvivors14043 : Finset ℕ :=
  binarySurvivors14203.filter (fun s => s < 14043)

theorem six_large_binary_survivor_counts :
    binarySurvivors14203.card = 218 ∧ farBinarySurvivors14043.card = 216 := by
  decide +kernel

private theorem checked_binary_window {chunk : ℕ} (hChunk : chunk < 35) :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 (9751 + 128 * chunk) rows =
      true := by
  interval_cases chunk
  exacts [
    binary_14203_slice_0_checked, binary_14203_slice_1_checked, binary_14203_slice_2_checked, binary_14203_slice_3_checked,
    binary_14203_slice_4_checked, binary_14203_slice_5_checked, binary_14203_slice_6_checked, binary_14203_slice_7_checked,
    binary_14203_slice_8_checked, binary_14203_slice_9_checked, binary_14203_slice_10_checked, binary_14203_slice_11_checked,
    binary_14203_slice_12_checked, binary_14203_slice_13_checked, binary_14203_slice_14_checked, binary_14203_slice_15_checked,
    binary_14203_slice_16_checked, binary_14203_slice_17_checked, binary_14203_slice_18_checked, binary_14203_slice_19_checked,
    binary_14203_slice_20_checked, binary_14203_slice_21_checked, binary_14203_slice_22_checked, binary_14203_slice_23_checked,
    binary_14203_slice_24_checked, binary_14203_slice_25_checked, binary_14203_slice_26_checked, binary_14203_slice_27_checked,
    binary_14203_slice_28_checked, binary_14203_slice_29_checked, binary_14203_slice_30_checked, binary_14203_slice_31_checked,
    binary_14203_slice_32_checked, binary_14203_slice_33_checked, binary_14203_slice_34_checked
  ]

/-- A prime half-index in the extended interval either survives the catalog
or supplies a checked nontrivial divisor of the normalized binary seed. -/
theorem binary_half_index_cases_below_14203 {s : ℕ} (hs : s.Prime) (hLo : 2503 ≤ s)
    (hHi : s < 14203) :
    s ∈ binarySurvivors14203 ∨
      ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
  by_cases hOld : s < 9751
  · rcases binary_half_index_survives_or_has_small_divisor hs hLo hOld with hKeep | hDvd
    · exact Or.inl (Finset.mem_union_left _ hKeep)
    · exact Or.inr hDvd
  let chunk := (s - 9751) / 128
  have hChunk : chunk < 35 := by dsimp only [chunk]; omega
  have hStart : 9751 + 128 * chunk ≤ s := by dsimp only [chunk]; omega
  have hEnd : s < 9751 + 128 * chunk + 128 := by dsimp only [chunk]; omega
  rcases binary_slice_cases_of_checked_for (checked_binary_window hChunk) (by omega)
      hs hStart hEnd hHi (by omega) with hKeep | hDvd
  · exact Or.inl (Finset.mem_union_right _ (List.mem_toFinset.mpr hKeep))
  · exact Or.inr hDvd

/-- In either 45-prime core the binary half-index belongs to the verified
218-entry catalog in the eighteen-exterior window with six large exteriors. -/
theorem core45_binary_half_index_mem_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 →
      padicValNat 2 n / 2 ∈ binarySurvivors14203 := by
  dsimp only
  intro hCount hG
  have hmLo := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hmHi := core45_m_lt_28406_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hs := core45_binary_half_prime_at_six_large h hS hm4 he4 hb hCore hCount hG
  refine (binary_half_index_cases_below_14203 hs (by omega) (by omega)).resolve_right ?_
  rintro ⟨d, hd, hdHi, hdDvd⟩
  rw [show 2 * (padicValNat 2 n / 2) = padicValNat 2 n by omega] at hdDvd
  exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
    (hdHi.trans_le (by decide +kernel))).1 hdDvd

/-- In the far profiles, the smaller binary bound leaves 216 catalog entries. -/
theorem core45_far_binary_half_index_mem_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 →
      padicValNat 2 n / 2 ∈ farBinarySurvivors14043 := by
  dsimp only
  intro hCount hG
  have hm := core45_far_m_lt_28086_at_six_large h hS hm4 he4 hb hCore hAbsent hCount hG
  exact Finset.mem_filter.mpr
    ⟨core45_binary_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG, by omega⟩

#print axioms six_large_binary_survivor_counts
#print axioms core45_binary_half_index_mem_at_six_large
#print axioms core45_far_binary_half_index_mem_at_six_large

end OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve
