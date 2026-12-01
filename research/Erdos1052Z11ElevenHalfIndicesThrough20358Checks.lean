import Erdos1052Z11ElevenHalfIndicesThrough20358Data
import Erdos1052Z11NearElevenWitnessCardinality
import Erdos1052Z11FiveLargeElevenWitnesses

namespace OMA.Erdos1052Z11ElevenHalfIndicesThrough20358

open OMA.Erdos1052Z11NearElevenWitnessCardinality (upperWitnessRows upperWitnessIndices)
open OMA.Erdos1052Z11FiveLargeElevenWitnesses
  (fiveLargeElevenWitnessRows fiveLargeElevenExcludedByDivisor)
open OMA.Erdos1052Z11FastPrimeCheck20538 (fastPrimeCheck fast_prime_check_iff)

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

private def excludedSlice (start : ℕ) : List ℕ :=
  ((upperWitnessRows ++ fiveLargeElevenWitnessRows).map Prod.fst).filter
    fun t => decide (start ≤ t ∧ t < start + 512)

private def retainedSlice (start : ℕ) : List ℕ :=
  let excluded := excludedSlice start
  (List.range' start 512).filter fun t =>
    (decide (t < 10180) && fastPrimeCheck t) && decide (t ∉ excluded)

private theorem mem_excluded_slice {start t : ℕ} (hLo : start ≤ t) (hHi : t < start + 512) :
    t ∈ excludedSlice start ↔ t ∈ upperWitnessIndices ∨ t ∈ fiveLargeElevenExcludedByDivisor := by
  change t ∈ excludedSlice start ↔ t ∈ (upperWitnessRows.map Prod.fst).toFinset ∨
    t ∈ (fiveLargeElevenWitnessRows.map Prod.fst).toFinset
  simp [excludedSlice, hLo, hHi, List.map_append]

private theorem mem_retained_slice {start t : ℕ} :
    t ∈ retainedSlice start ↔ start ≤ t ∧ t < start + 512 ∧ t < 10180 ∧
      fastPrimeCheck t = true ∧ t ∉ upperWitnessIndices ∧ t ∉ fiveLargeElevenExcludedByDivisor := by
  simp only [retainedSlice, List.mem_filter, List.mem_range'_1, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hLo, hHi⟩, ⟨⟨hBound, hPrime⟩, hExcluded⟩⟩
    have hNo := not_or.mp ((mem_excluded_slice hLo hHi).not.mp hExcluded)
    exact ⟨hLo, hHi, hBound, hPrime, hNo.1, hNo.2⟩
  · rintro ⟨hLo, hHi, hBound, hPrime, hNoOld, hNoNew⟩
    refine ⟨⟨hLo, hHi⟩, ⟨⟨hBound, hPrime⟩, ?_⟩⟩
    exact (mem_excluded_slice hLo hHi).not.mpr (not_or.mpr ⟨hNoOld, hNoNew⟩)

-- Restrict both existing lists of witnesses to each interval before the prime trial.

private theorem page_0 : elevenHalfPageThrough20358 0 =
    retainedSlice (1889 + 512 * 0) := by
  decide +kernel

private theorem page_1 : elevenHalfPageThrough20358 1 =
    retainedSlice (1889 + 512 * 1) := by
  decide +kernel

private theorem page_2 : elevenHalfPageThrough20358 2 =
    retainedSlice (1889 + 512 * 2) := by
  decide +kernel

private theorem page_3 : elevenHalfPageThrough20358 3 =
    retainedSlice (1889 + 512 * 3) := by
  decide +kernel

private theorem page_4 : elevenHalfPageThrough20358 4 =
    retainedSlice (1889 + 512 * 4) := by
  decide +kernel

private theorem page_5 : elevenHalfPageThrough20358 5 =
    retainedSlice (1889 + 512 * 5) := by
  decide +kernel

private theorem page_6 : elevenHalfPageThrough20358 6 =
    retainedSlice (1889 + 512 * 6) := by
  decide +kernel

private theorem page_7 : elevenHalfPageThrough20358 7 =
    retainedSlice (1889 + 512 * 7) := by
  decide +kernel

private theorem page_8 : elevenHalfPageThrough20358 8 =
    retainedSlice (1889 + 512 * 8) := by
  decide +kernel

private theorem page_9 : elevenHalfPageThrough20358 9 =
    retainedSlice (1889 + 512 * 9) := by
  decide +kernel

private theorem page_10 : elevenHalfPageThrough20358 10 =
    retainedSlice (1889 + 512 * 10) := by
  decide +kernel

private theorem page_11 : elevenHalfPageThrough20358 11 =
    retainedSlice (1889 + 512 * 11) := by
  decide +kernel

private theorem page_12 : elevenHalfPageThrough20358 12 =
    retainedSlice (1889 + 512 * 12) := by
  decide +kernel

private theorem page_13 : elevenHalfPageThrough20358 13 =
    retainedSlice (1889 + 512 * 13) := by
  decide +kernel

private theorem page_14 : elevenHalfPageThrough20358 14 =
    retainedSlice (1889 + 512 * 14) := by
  decide +kernel

private theorem page_15 : elevenHalfPageThrough20358 15 =
    retainedSlice (1889 + 512 * 15) := by
  decide +kernel

private theorem page_16 : elevenHalfPageThrough20358 16 =
    retainedSlice (1889 + 512 * 16) := by
  decide +kernel

private theorem page_checked {i : ℕ} (hi : i < 17) :
    elevenHalfPageThrough20358 i = retainedSlice (1889 + 512 * i) := by
  interval_cases i
  · exact page_0
  · exact page_1
  · exact page_2
  · exact page_3
  · exact page_4
  · exact page_5
  · exact page_6
  · exact page_7
  · exact page_8
  · exact page_9
  · exact page_10
  · exact page_11
  · exact page_12
  · exact page_13
  · exact page_14
  · exact page_15
  · exact page_16

/-- Membership is exactly primality in the window with both certified exclusion lists removed. -/
theorem mem_eleven_halves_through_20358_iff {t : ℕ} :
    t ∈ elevenHalvesThrough20358 ↔ 1889 ≤ t ∧ t < 10180 ∧ t.Prime ∧
      t ∉ upperWitnessIndices ∧ t ∉ fiveLargeElevenExcludedByDivisor := by
  simp only [elevenHalvesThrough20358, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, ht⟩
    rw [page_checked (List.mem_range.mp hi)] at ht
    obtain ⟨hStart, _, hHi, hFast, hNoOld, hNoNew⟩ := mem_retained_slice.mp ht
    have hLo : 1889 ≤ t := by omega
    exact ⟨hLo, hHi, (fast_prime_check_iff (by omega) (by omega)).mp hFast, hNoOld, hNoNew⟩
  · rintro ⟨hLo, hHi, hPrime, hNoOld, hNoNew⟩
    let i := (t - 1889) / 512
    have hi : i < 17 := by dsimp only [i]; omega
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    rw [page_checked hi]
    exact mem_retained_slice.mpr ⟨by dsimp only [i]; omega, by dsimp only [i]; omega,
      hHi, (fast_prime_check_iff (by omega) (by omega)).mpr hPrime, hNoOld, hNoNew⟩

#print axioms mem_eleven_halves_through_20358_iff

end OMA.Erdos1052Z11ElevenHalfIndicesThrough20358
