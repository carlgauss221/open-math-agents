import Erdos1052H2IndexRefinement30720
import Erdos1052H2AdditionalIndexExclusions32768

namespace OMA.Erdos1052H2IndexRefinement32768

open scoped BigOperators
open OMA.Erdos1052H2ExponentCongruence (exponent_congruences)
open OMA.Erdos1052H2IndexRefinement30720
  (candidatePrimeIndicesBelow30720 prime_index_eq_three_or_candidate_or_ge_30720)
open OMA.Erdos1052H2PrimeHalfBelowSquare (exponent_has_one_large_prime_2657)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

open OMA.Erdos1052H2AdditionalIndexExclusions32768 (excludedPrimeIndices certificates_exclude)

/-- The remaining prime indices other than 3 below 32768. -/
def candidatePrimeIndicesBelow32768 : List ℕ :=
  candidatePrimeIndicesBelow30720 ++
  [30881, 30931, 30977, 31153, 31193, 31321, 31337, 31393, 31513, 31601, 31721, 31729,
   32003, 32057, 32089, 32251, 32363, 32497, 32561, 32611, 32713]

-- A nonzero entry certifies a proper factor at the corresponding residue 1 or 3 modulo 8.
private def divisorRow : ℕ → Array ℕ
  | 0 => #[31, 3, 3, 79, 7, 59, 5, 3, 3, 5, 19, 0, 29, 3, 3, 7]
  | 1 => #[5, 17, 7, 3, 3, 0, 0, 11, 0, 3, 3, 29, 11, 5, 0, 3]
  | 2 => #[3, 0, 59, 0, 5, 3, 3, 5, 0, 89, 17, 3, 3, 11, 5, 31]
  | 3 => #[19, 3, 3, 17, 157, 0, 0, 3, 3, 7, 13, 5, 7, 3, 3, 0]
  | 4 => #[0, 13, 5, 3, 3, 5, 29, 7, 11, 3, 3, 0, 5, 19, 0, 3]
  | 5 => #[3, 37, 61, 0, 13, 3, 3, 47, 7, 5, 0, 3, 3, 0, 11, 137]
  | 6 => #[5, 3, 3, 5, 0, 0, 7, 3, 3, 0, 5, 0, 0, 3, 3, 11]
  | 7 => #[71, 7, 0, 3, 3, 13, 0, 5, 41, 3, 3, 23, 19, 0, 5, 3]
  | 8 => #[3, 5, 7, 157, 0, 3, 3, 0, 5, 0, 11, 3, 3, 7, 67, 13]
  | 9 => #[7, 3, 3, 0, 173, 5, 0, 3, 3, 17, 0, 7, 5, 3, 3, 5]
  | 10 => #[11, 79, 13, 3, 3, 0, 5, 0, 0, 3, 3, 31, 7, 101, 89, 3]
  | 11 => #[3, 11, 17, 5, 23, 3, 3, 7, 83, 163, 5, 3, 3, 5, 0, 19]
  | 12 => #[0, 3, 3, 13, 5, 7, 0, 3, 3, 29, 41, 0, 11, 3, 3, 0]
  | 13 => #[139, 5, 37, 3, 3, 131, 7, 23, 5, 3, 3, 5, 0, 11, 73, 3]
  | 14 => #[3, 7, 5, 0, 7, 3, 3, 0, 0, 31, 0, 3, 3, 0, 19, 5]
  | 15 => #[13, 3, 3, 11, 29, 0, 5, 3, 3, 5, 0, 0, 0, 3, 3, 17]
  | 16 => #[5, 53, 113, 3, 3, 23, 0, 0, 43, 3, 3, 7, 0, 5, 7, 3]
  | 17 => #[3, 13, 0, 47, 5, 3, 3, 5, 17, 7, 0, 3, 3, 0, 5, 11]
  | 18 => #[0, 3, 3, 0, 11, 0, 167, 3, 3, 0, 7, 5, 137, 3, 3, 37]
  | 19 => #[109, 19, 5, 3, 3, 5, 31, 0, 7, 3, 3, 113, 5, 29, 13, 3]
  | 20 => #[3, 0, 0, 7, 101, 3, 3, 0, 103, 5, 179, 3, 3, 0, 0, 0]
  | 21 => #[5, 3, 3, 5, 7, 0, 0, 3, 3, 0, 5, 97, 17, 3, 3, 7]
  | 22 => #[19, 11, 7, 3, 3, 17, 11, 5, 29, 3, 3, 53, 23, 7, 5, 3]
  | 23 => #[3, 5, 13, 0, 31, 3, 3, 11, 5, 13, 0, 3, 3, 19, 7, 0]
  | 24 => #[0, 3, 3, 41, 59, 5, 19, 3, 3, 7, 0, 0, 5, 3, 3, 5]
  | 25 => #[0, 0, 11, 3, 3, 73, 5, 7, 0, 3, 3, 0, 0, 0, 0, 3]
  | 26 => #[3, 139, 29, 5, 0, 3, 3, 0, 7, 17, 5, 3, 3, 5, 0, 0]
  | 27 => #[37, 3, 3, 7, 5, 0, 7, 3, 3, 11, 53, 0, 0, 3, 3, 0]
  | 28 => #[13, 5, 17, 3, 3, 0, 0, 13, 5, 3, 3, 5, 0, 0, 0, 3]
  | 29 => #[3, 0, 5, 0, 11, 3, 3, 0, 0, 0, 13, 3, 3, 7, 0, 5]
  | 30 => #[7, 3, 3, 103, 17, 11, 5, 3, 3, 5, 11, 7, 97, 3, 3, 19]
  | 31 => #[5, 0, 0, 3, 3, 43, 23, 71, 19, 3, 3, 11, 7, 5, 181, 3]
  | _ => #[]

private def recordedDivisor (d : ℕ) : ℕ :=
  (divisorRow ((d - 30720) / 64)).getD (2 * (d % 64 / 8) + if d % 8 = 1 then 0 else 1) 0

private def covered (d : ℕ) : Bool :=
  !(decide (d % 8 = 1 ∨ d % 8 = 3)) ||
  (decide (1 < recordedDivisor d ∧ recordedDivisor d < d ∧ recordedDivisor d ∣ d)) ||
  candidatePrimeIndicesBelow32768.contains d || excludedPrimeIndices.contains d

private def checkedBlock (i : Fin 32) : Prop :=
  (List.range' (30720 + 64 * (i : ℕ)) 64).all covered = true

section Coverage

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private theorem block_0 : checkedBlock ⟨0, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_1 : checkedBlock ⟨1, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_2 : checkedBlock ⟨2, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_3 : checkedBlock ⟨3, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_4 : checkedBlock ⟨4, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_5 : checkedBlock ⟨5, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_6 : checkedBlock ⟨6, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_7 : checkedBlock ⟨7, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_8 : checkedBlock ⟨8, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_9 : checkedBlock ⟨9, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_10 : checkedBlock ⟨10, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_11 : checkedBlock ⟨11, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_12 : checkedBlock ⟨12, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_13 : checkedBlock ⟨13, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_14 : checkedBlock ⟨14, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_15 : checkedBlock ⟨15, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_16 : checkedBlock ⟨16, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_17 : checkedBlock ⟨17, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_18 : checkedBlock ⟨18, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_19 : checkedBlock ⟨19, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_20 : checkedBlock ⟨20, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_21 : checkedBlock ⟨21, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_22 : checkedBlock ⟨22, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_23 : checkedBlock ⟨23, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_24 : checkedBlock ⟨24, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_25 : checkedBlock ⟨25, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_26 : checkedBlock ⟨26, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_27 : checkedBlock ⟨27, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_28 : checkedBlock ⟨28, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_29 : checkedBlock ⟨29, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_30 : checkedBlock ⟨30, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem block_31 : checkedBlock ⟨31, by decide⟩ := by
  unfold checkedBlock
  decide

private theorem checked_blocks (i : Fin 32) : checkedBlock i := by
  fin_cases i
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19
  · exact block_20
  · exact block_21
  · exact block_22
  · exact block_23
  · exact block_24
  · exact block_25
  · exact block_26
  · exact block_27
  · exact block_28
  · exact block_29
  · exact block_30
  · exact block_31

end Coverage

private theorem rangeCovered {d : ℕ} (hlo : 30720 ≤ d) (hhi : d < 32768) : covered d = true := by
  let i : Fin 32 := ⟨(d - 30720) / 64, by omega⟩
  have hmem : d ∈ List.range' (30720 + 64 * (i : ℕ)) 64 := by
    apply List.mem_range'_1.mpr
    dsimp only [i]
    omega
  exact List.all_eq_true.mp (checked_blocks i) d hmem

/-- The prime factors of half the valuation that survive below 32768. -/
theorem prime_index_eq_three_or_candidate_or_ge_32768 {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) {d : ℕ} (hd : d.Prime) (hdiv : d ∣ m / 2) :
    d = 3 ∨ d ∈ candidatePrimeIndicesBelow32768 ∨ 32768 ≤ d := by
  rcases prime_index_eq_three_or_candidate_or_ge_30720 hZ hP E hm4 hd hdiv with h3 | hsmall | hlo
  · exact Or.inl h3
  · exact Or.inr (Or.inl (List.mem_append.mpr (Or.inl hsmall)))
  by_cases hhi : 32768 ≤ d
  · exact Or.inr (Or.inr hhi)
  have hres := (exponent_congruences hZ hP E hm4).2.2.2.2 d hdiv
  have available := rangeCovered hlo (Nat.lt_of_not_ge hhi)
  have choices : d ∈ candidatePrimeIndicesBelow32768 ∨ d ∈ excludedPrimeIndices := by
    have hnot : ¬ (1 < recordedDivisor d ∧ recordedDivisor d < d ∧ recordedDivisor d ∣ d) :=
      fun ⟨hone, hlt, hdiv⟩ => (Nat.not_prime_of_dvd_of_lt hdiv hone hlt) hd
    simpa [covered, hres, hnot, List.contains_iff_mem, Bool.or_eq_true] using available
  rcases choices with h | h
  · exact Or.inr (Or.inl h)
  · exact (certificates_exclude hZ hP E hm4 d (List.mem_append.mpr (Or.inl h)) hdiv).elim

/-- The small-valuation alternatives are multiples of the remaining prime indices. -/
theorem exponent_choices_below_65536_or_196608 {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 6 < m) :
    (¬ 3 ∣ m → m < 65536 → ∃ p ∈ candidatePrimeIndicesBelow32768, m = 2 * p) ∧
    (3 ∣ m → m < 196608 → ∃ p ∈ candidatePrimeIndicesBelow32768, m = 6 * p) := by
  have restrict {p : ℕ} (hp : p.Prime) (hp0 : 2657 ≤ p)
      (hpd : p ∣ m / 2) (hplt : p < 32768) : p ∈ candidatePrimeIndicesBelow32768 := by
    rcases prime_index_eq_three_or_candidate_or_ge_32768 hZ hP E hm4 hp hpd with h | h | h
    · omega
    · exact h
    · omega
  have shape := exponent_has_one_large_prime_2657 hZ hP E hm4 hm
  constructor
  · intro h3 hlt
    obtain ⟨p, hp, hp0, hmp⟩ := shape.1 h3 (hlt.trans_le (by decide))
    have hpd : p ∣ m / 2 := ⟨1, by omega⟩
    exact ⟨p, restrict hp hp0 hpd (by omega), hmp⟩
  · intro h3 hlt
    obtain ⟨p, hp, hp0, hmp⟩ := shape.2 h3 (hlt.trans_le (by decide))
    have hpd : p ∣ m / 2 := ⟨3, by omega⟩
    exact ⟨p, restrict hp hp0 hpd (by omega), hmp⟩

/-- The resulting intervals for the two-adic valuation of the original integer. -/
theorem valuation_choices_below_65536_or_196608 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n) :
    let m := padicValNat 2 n
    (¬ 3 ∣ m → m < 65536 → ∃ p ∈ candidatePrimeIndicesBelow32768, m = 2 * p) ∧
    (3 ∣ m → m < 196608 → ∃ p ∈ candidatePrimeIndicesBelow32768, m = 6 * p) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact exponent_choices_below_65536_or_196608 hZ hP E h4 hm

set_option maxRecDepth 65536 in
/-- 126 prime indices other than 3 survive below 32768. -/
theorem prime_candidates_count : candidatePrimeIndicesBelow32768.length = 126 := by decide

end OMA.Erdos1052H2IndexRefinement32768
