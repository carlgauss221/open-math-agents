import Erdos1052Z11SingleNonseedJointResidueChecks
import Erdos1052Z11SixLargeElevenHalfIndexCounts
import Erdos1052Z11FastPrimeCheck20538

namespace OMA.Erdos1052Z11SingleNonseedJointResidueCases

open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
  (elevenSurvivors61390 mem_elevenSurvivors61390 additional_eleven_survivor_range)
open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve
  (nearSixteenElevenSurvivors nearUpperElevenExcluded)
open OMA.Erdos1052Z11NearElevenWitnessCardinality (upperWitnessRows)
open OMA.Erdos1052Z11FiveLargeElevenWitnesses
  (fiveLargeElevenExcludedByDivisor fiveLargeElevenWitnessRows)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open OMA.Erdos1052Z11FastPrimeCheck20538 (fastPrimeCheck fast_prime_check_iff)

set_option maxRecDepth 22000
set_option maxHeartbeats 14000000

private def earlierWitnessWindow : List (ℕ × ℕ) :=
  OMA.Erdos1052Z11NearElevenWitnessPage0.rows.takeWhile (fun row => decide (row.1 < 2577))

private def laterWitnessWindow : List (ℕ × ℕ) :=
  fiveLargeElevenWitnessRows.takeWhile (fun row => decide (row.1 < 2577))

private def elevenExcludedInWindow (t : ℕ) : Bool :=
  earlierWitnessWindow.any (fun row => row.1 == t) ||
    laterWitnessWindow.any (fun row => row.1 == t)

private theorem eleven_excluded_of_check {t : ℕ} (hCheck : elevenExcludedInWindow t = true) :
    t ∈ nearUpperElevenExcluded ∨ t ∈ fiveLargeElevenExcludedByDivisor := by
  rcases Bool.or_eq_true_iff.mp hCheck with hEarly | hLate
  · obtain ⟨row, hMem, hEq⟩ := List.any_eq_true.mp hEarly
    have hRow : row.1 = t := beq_iff_eq.mp hEq
    have hOld := List.takeWhile_subset (l := OMA.Erdos1052Z11NearElevenWitnessPage0.rows)
      (fun r => decide (r.1 < 2577)) hMem
    left
    change t ∈ (upperWitnessRows.map Prod.fst).toFinset
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨row, ?_, hRow⟩)
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hOld))))
  · obtain ⟨row, hMem, hEq⟩ := List.any_eq_true.mp hLate
    have hRow : row.1 = t := beq_iff_eq.mp hEq
    have hOld := List.takeWhile_subset (l := fiveLargeElevenWitnessRows)
      (fun r => decide (r.1 < 2577)) hMem
    right
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨row, hOld, hRow⟩)

def elevenWindowCheck (start count : ℕ) : Bool :=
  (List.range' start count).all fun t =>
    if fastPrimeCheck t then elevenExcludedInWindow t || decide (2 * t ∈ elevenExponents)
    else true

theorem eleven_window_append {start n m : ℕ}
    (hFirst : elevenWindowCheck start n = true)
    (hSecond : elevenWindowCheck (start + n) m = true) :
    elevenWindowCheck start (n + m) = true := by
  unfold elevenWindowCheck at *
  rw [← List.range'_append_1, List.all_append, hFirst, hSecond]
  rfl

/-- The published half-index sieve reduces the window to the listed exponents. -/
theorem eleven_exponent_mem_of_window_check {count e : ℕ}
    (hCheck : elevenWindowCheck 1447 count = true) (hCount : count ≤ 1130)
    (heLo : 2894 ≤ e) (heHi : e < 2 * (1447 + count)) (he4 : e % 4 = 2)
    (ht : e / 2 ∈ elevenSurvivors61390) : e ∈ elevenExponents := by
  let t := e / 2
  change t ∈ elevenSurvivors61390 at ht
  have htLo : 1447 ≤ t := by dsimp only [t]; omega
  have htHi : t < 1447 + count := by dsimp only [t]; omega
  have heEq : 2 * t = e := by dsimp only [t]; omega
  rcases mem_elevenSurvivors61390.mp ht with h191 | h193 | hOld | hNew
  · omega
  · omega
  · obtain ⟨hNearFiltered, hNotNew⟩ := Finset.mem_sdiff.mp hOld
    have hNear : t ∈ nearSixteenElevenSurvivors := (Finset.mem_filter.mp hNearFiltered).1
    rcases Finset.mem_union.mp hNear with hInitial | hUpper
    · have hBelow : ∀ k ∈ elevenSurvivors, k < 1382 := by decide +kernel
      exact ((hBelow t hInitial).not_ge (by omega)).elim
    · obtain ⟨hPrimeMem, hNotUpper⟩ := Finset.mem_sdiff.mp hUpper
      obtain ⟨hIco, hPrime⟩ := Finset.mem_filter.mp hPrimeMem
      obtain ⟨htMin, htMax⟩ := Finset.mem_Ico.mp hIco
      have hFast : fastPrimeCheck t = true := (fast_prime_check_iff htMin htMax).mpr hPrime
      have hIndex : t ∈ List.range' 1447 count := List.mem_range'_1.mpr ⟨htLo, htHi⟩
      have h := List.all_eq_true.mp hCheck t hIndex
      change (if fastPrimeCheck t = true then elevenExcludedInWindow t || decide (2 * t ∈ elevenExponents)
        else true) = true at h
      rw [if_pos hFast] at h
      rcases Bool.or_eq_true_iff.mp h with hExcluded | hTable
      · rcases eleven_excluded_of_check hExcluded with hEarly | hLate
        · exact (hNotUpper hEarly).elim
        · exact (hNotNew (Finset.mem_insert_of_mem hLate)).elim
      · rw [← heEq]
        exact of_decide_eq_true hTable
  · have hStart := (additional_eleven_survivor_range hNew).1
    omega

def sophieWindowCheck (start count : ℕ) : Bool :=
  (List.range' start count).all fun s =>
    if fastPrimeCheck s && decide (s % 8 = 1 ∨ s % 8 = 3) then
      decide (s ∈ sophieBinaryIndices)
    else true

theorem sophie_window_append {start n m : ℕ}
    (hFirst : sophieWindowCheck start n = true)
    (hSecond : sophieWindowCheck (start + n) m = true) :
    sophieWindowCheck start (n + m) = true := by
  unfold sophieWindowCheck at *
  rw [← List.range'_append_1, List.all_append, hFirst, hSecond]
  rfl

theorem sophie_index_mem_of_window_check {count s : ℕ}
    (hCheck : sophieWindowCheck 2503 count = true)
    (hsPrime : s.Prime) (hsLo : 2503 ≤ s) (hsHi : s < 2503 + count)
    (hsSmall : s < 20538) (hsMod : s % 8 = 1 ∨ s % 8 = 3) :
    s ∈ sophieBinaryIndices := by
  have hFast : fastPrimeCheck s = true := (fast_prime_check_iff (by omega) hsSmall).mpr hsPrime
  have hIndex : s ∈ List.range' 2503 count := List.mem_range'_1.mpr ⟨hsLo, hsHi⟩
  have h := List.all_eq_true.mp hCheck s hIndex
  have hCond : (fastPrimeCheck s && decide (s % 8 = 1 ∨ s % 8 = 3)) = true :=
    Bool.and_eq_true_iff.mpr ⟨hFast, decide_eq_true hsMod⟩
  change (if (fastPrimeCheck s && decide (s % 8 = 1 ∨ s % 8 = 3)) = true then
    decide (s ∈ sophieBinaryIndices) else true) = true at h
  rw [if_pos hCond] at h
  exact of_decide_eq_true h

end OMA.Erdos1052Z11SingleNonseedJointResidueCases
