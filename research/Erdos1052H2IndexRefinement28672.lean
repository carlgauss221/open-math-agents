import Erdos1052H2IndexRefinement26624
import Erdos1052H2AdditionalIndexExclusions28672

namespace OMA.Erdos1052H2IndexRefinement28672

open scoped BigOperators
open OMA.Erdos1052H2ExponentCongruence (exponent_congruences)
open OMA.Erdos1052H2IndexRefinement26624
  (candidatePrimeIndicesBelow26624 prime_index_eq_three_or_candidate_or_ge_26624)
open OMA.Erdos1052H2PrimeHalfBelowSquare (exponent_has_one_large_prime_2657)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

open OMA.Erdos1052H2AdditionalIndexExclusions28672 (excludedPrimeIndices certificates_exclude)

/-- The remaining prime indices other than 3 below 28672. -/
def candidatePrimeIndicesBelow28672 : List ℕ :=
  candidatePrimeIndicesBelow26624 ++
  [26627, 26921, 27011, 27281, 27361, 27449, 27529, 27673, 28283, 28387, 28579, 28627]

-- A nonzero entry certifies a proper factor at the corresponding residue 1 or 3 modulo 8.
private def divisorRow : ℕ → Array ℕ
  | 0 => #[3, 0, 0, 5, 0, 3, 3, 29, 19, 53, 5, 3, 3, 5, 0, 0]
  | 1 => #[13, 3, 3, 0, 5, 17, 0, 3, 3, 0, 0, 0, 0, 3, 3, 7]
  | 2 => #[31, 5, 7, 3, 3, 19, 0, 61, 5, 3, 3, 5, 0, 7, 17, 3]
  | 3 => #[3, 13, 5, 139, 0, 3, 3, 17, 0, 11, 107, 3, 3, 67, 7, 5]
  | 4 => #[0, 3, 3, 0, 13, 37, 5, 3, 3, 5, 0, 13, 7, 3, 3, 11]
  | 5 => #[5, 0, 0, 3, 3, 59, 149, 7, 53, 3, 3, 0, 0, 5, 13, 3]
  | 6 => #[3, 0, 0, 41, 5, 3, 3, 5, 7, 0, 11, 3, 3, 0, 5, 0]
  | 7 => #[0, 3, 3, 7, 103, 0, 7, 3, 3, 0, 19, 5, 37, 3, 3, 13]
  | 8 => #[11, 7, 5, 3, 3, 5, 157, 23, 101, 3, 3, 0, 5, 31, 71, 3]
  | 9 => #[3, 11, 7, 0, 17, 3, 3, 19, 113, 5, 0, 3, 3, 7, 97, 0]
  | 10 => #[5, 3, 3, 5, 0, 0, 29, 3, 3, 0, 5, 7, 11, 3, 3, 89]
  | 11 => #[0, 151, 0, 3, 3, 23, 17, 5, 0, 3, 3, 101, 7, 11, 5, 3]
  | 12 => #[3, 5, 11, 67, 0, 3, 3, 7, 5, 0, 7, 3, 3, 13, 0, 97]
  | 13 => #[0, 3, 3, 11, 83, 5, 0, 3, 3, 37, 31, 107, 5, 3, 3, 5]
  | 14 => #[13, 17, 0, 3, 3, 0, 5, 13, 59, 3, 3, 43, 19, 79, 11, 3]
  | 15 => #[3, 7, 41, 5, 7, 3, 3, 0, 0, 71, 5, 3, 3, 5, 131, 7]
  | 16 => #[43, 3, 3, 17, 5, 73, 0, 3, 3, 19, 0, 0, 0, 3, 3, 103]
  | 17 => #[7, 5, 19, 3, 3, 11, 0, 0, 5, 3, 3, 5, 17, 0, 7, 3]
  | 18 => #[3, 0, 5, 37, 0, 3, 3, 0, 0, 7, 0, 3, 3, 0, 13, 5]
  | 19 => #[11, 3, 3, 0, 89, 13, 5, 3, 3, 5, 7, 0, 167, 3, 3, 23]
  | 20 => #[5, 11, 103, 3, 3, 7, 11, 17, 7, 3, 3, 0, 0, 5, 0, 3]
  | 21 => #[3, 83, 101, 7, 5, 3, 3, 5, 0, 41, 37, 3, 3, 0, 5, 0]
  | 22 => #[17, 3, 3, 29, 7, 0, 0, 3, 3, 13, 67, 5, 0, 3, 3, 7]
  | 23 => #[0, 0, 5, 3, 3, 5, 61, 0, 23, 3, 3, 19, 5, 7, 47, 3]
  | 24 => #[3, 0, 17, 11, 19, 3, 3, 71, 11, 5, 0, 3, 3, 0, 7, 0]
  | 25 => #[5, 3, 3, 5, 31, 61, 13, 3, 3, 7, 5, 23, 7, 3, 3, 0]
  | 26 => #[0, 19, 0, 3, 3, 0, 23, 5, 127, 3, 3, 41, 43, 17, 5, 3]
  | 27 => #[3, 5, 79, 113, 11, 3, 3, 13, 5, 0, 0, 3, 3, 0, 0, 0]
  | 28 => #[157, 3, 3, 7, 0, 5, 7, 3, 3, 23, 11, 149, 5, 3, 3, 5]
  | 29 => #[19, 7, 31, 3, 3, 0, 5, 29, 0, 3, 3, 11, 47, 103, 0, 3]
  | 30 => #[3, 0, 7, 5, 13, 3, 3, 0, 17, 0, 5, 3, 3, 5, 37, 0]
  | 31 => #[7, 3, 3, 0, 5, 0, 11, 3, 3, 0, 0, 7, 0, 3, 3, 109]
  | _ => #[]

private def recordedDivisor (d : ℕ) : ℕ :=
  (divisorRow ((d - 26624) / 64)).getD (2 * (d % 64 / 8) + if d % 8 = 1 then 0 else 1) 0

private def covered (d : ℕ) : Bool :=
  !(decide (d % 8 = 1 ∨ d % 8 = 3)) ||
  (decide (1 < recordedDivisor d ∧ recordedDivisor d < d ∧ recordedDivisor d ∣ d)) ||
  candidatePrimeIndicesBelow28672.contains d || excludedPrimeIndices.contains d

private def checkedBlock (i : Fin 32) : Prop :=
  (List.range' (26624 + 64 * (i : ℕ)) 64).all covered = true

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

private theorem rangeCovered {d : ℕ} (hlo : 26624 ≤ d) (hhi : d < 28672) : covered d = true := by
  let i : Fin 32 := ⟨(d - 26624) / 64, by omega⟩
  have hmem : d ∈ List.range' (26624 + 64 * (i : ℕ)) 64 := by
    apply List.mem_range'_1.mpr
    dsimp only [i]
    omega
  exact List.all_eq_true.mp (checked_blocks i) d hmem

/-- The prime factors of half the valuation that survive below 28672. -/
theorem prime_index_eq_three_or_candidate_or_ge_28672 {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) {d : ℕ} (hd : d.Prime) (hdiv : d ∣ m / 2) :
    d = 3 ∨ d ∈ candidatePrimeIndicesBelow28672 ∨ 28672 ≤ d := by
  rcases prime_index_eq_three_or_candidate_or_ge_26624 hZ hP E hm4 hd hdiv with h3 | hsmall | hlo
  · exact Or.inl h3
  · exact Or.inr (Or.inl (List.mem_append.mpr (Or.inl hsmall)))
  by_cases hhi : 28672 ≤ d
  · exact Or.inr (Or.inr hhi)
  have hres := (exponent_congruences hZ hP E hm4).2.2.2.2 d hdiv
  have available := rangeCovered hlo (Nat.lt_of_not_ge hhi)
  have choices : d ∈ candidatePrimeIndicesBelow28672 ∨ d ∈ excludedPrimeIndices := by
    have hnot : ¬ (1 < recordedDivisor d ∧ recordedDivisor d < d ∧ recordedDivisor d ∣ d) :=
      fun ⟨hone, hlt, hdiv⟩ => (Nat.not_prime_of_dvd_of_lt hdiv hone hlt) hd
    simpa [covered, hres, hnot, List.contains_iff_mem, Bool.or_eq_true] using available
  rcases choices with h | h
  · exact Or.inr (Or.inl h)
  · exact (certificates_exclude hZ hP E hm4 d (List.mem_append.mpr (Or.inl h)) hdiv).elim

/-- The small-valuation alternatives are multiples of the remaining prime indices. -/
theorem exponent_choices_below_57344_or_172032 {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 6 < m) :
    (¬ 3 ∣ m → m < 57344 → ∃ p ∈ candidatePrimeIndicesBelow28672, m = 2 * p) ∧
    (3 ∣ m → m < 172032 → ∃ p ∈ candidatePrimeIndicesBelow28672, m = 6 * p) := by
  have restrict {p : ℕ} (hp : p.Prime) (hp0 : 2657 ≤ p)
      (hpd : p ∣ m / 2) (hplt : p < 28672) : p ∈ candidatePrimeIndicesBelow28672 := by
    rcases prime_index_eq_three_or_candidate_or_ge_28672 hZ hP E hm4 hp hpd with h | h | h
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
theorem valuation_choices_below_57344_or_172032 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n) :
    let m := padicValNat 2 n
    (¬ 3 ∣ m → m < 57344 → ∃ p ∈ candidatePrimeIndicesBelow28672, m = 2 * p) ∧
    (3 ∣ m → m < 172032 → ∃ p ∈ candidatePrimeIndicesBelow28672, m = 6 * p) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact exponent_choices_below_57344_or_172032 hZ hP E h4 hm

/-- 89 prime indices other than 3 survive below 28672. -/
theorem prime_candidates_count : candidatePrimeIndicesBelow28672.length = 89 := by decide

end OMA.Erdos1052H2IndexRefinement28672
