import Erdos1052Z11NearNineSingleElevenFactorAtTwenty

namespace OMA.Erdos1052Z11NearSingleElevenOriginalFacts

open OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck
  (nearPrimeElevenIndexPass nearPrimeElevenIndexRange)
open OMA.Erdos1052Z11NearNineSingleElevenFactorAtTwenty (nearPrimeElevenHalfCandidates)

set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem index_range_append (start left right : ℕ) :
    nearPrimeElevenIndexRange start left ++ nearPrimeElevenIndexRange (start + left) right =
      nearPrimeElevenIndexRange start (left + right) := by
  unfold nearPrimeElevenIndexRange
  rw [← List.filter_append, List.range'_append_1]

private theorem index_range_join (start first second third middle last size : ℕ)
    (hMiddle : start + first = middle) (hLast : middle + second = last)
    (hSize : first + (second + third) = size) :
    nearPrimeElevenIndexRange start first ++
      (nearPrimeElevenIndexRange middle second ++ nearPrimeElevenIndexRange last third) =
        nearPrimeElevenIndexRange start size := by
  rw [← hLast, index_range_append middle second third, ← hMiddle,
    index_range_append start first (second + third), hSize]

private theorem candidates_eq_range :
    nearPrimeElevenHalfCandidates = nearPrimeElevenIndexRange 191 124743 :=
  index_range_join 191 42000 42000 40743 42191 84191 124743 rfl rfl rfl

private theorem index_range_mem {start size t : ℕ} :
    t ∈ nearPrimeElevenIndexRange start size ↔
      (start ≤ t ∧ t < start + size) ∧ nearPrimeElevenIndexPass t = true := by
  simp only [nearPrimeElevenIndexRange, List.mem_filter, List.mem_range'_1]

private theorem close_index_interval {t : ℕ} (p : Prop) :
    (191 ≤ t ∧ t < 191 + 124743) ∧ p ↔ 191 ≤ t ∧ t ≤ 124933 ∧ p := by
  constructor
  · rintro ⟨⟨hLo, hHi⟩, hP⟩
    exact ⟨hLo, by omega, hP⟩
  · rintro ⟨hLo, hHi, hP⟩
    exact ⟨⟨hLo, by omega⟩, hP⟩

/-- Membership in the original list is the interval condition and the certified index test. -/
theorem mem_near_prime_eleven_half_candidates {t : ℕ} :
    t ∈ nearPrimeElevenHalfCandidates ↔ 191 ≤ t ∧ t ≤ 124933 ∧ nearPrimeElevenIndexPass t = true :=
  (Iff.of_eq (congrArg (fun indices : List ℕ => t ∈ indices) candidates_eq_range)).trans
    (index_range_mem.trans (close_index_interval (nearPrimeElevenIndexPass t = true)))

private theorem index_range_nodup (start size : ℕ) : (nearPrimeElevenIndexRange start size).Nodup :=
  (List.nodup_range' (s := start) (n := size)).filter nearPrimeElevenIndexPass

/-- The original list is a filtered interval, so it has no repeats. -/
theorem near_prime_eleven_half_candidates_nodup : nearPrimeElevenHalfCandidates.Nodup :=
  (congrArg List.Nodup candidates_eq_range).mpr (index_range_nodup 191 124743)

#print axioms mem_near_prime_eleven_half_candidates
#print axioms near_prime_eleven_half_candidates_nodup

end OMA.Erdos1052Z11NearSingleElevenOriginalFacts
