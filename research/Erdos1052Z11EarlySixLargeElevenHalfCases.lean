import Erdos1052Z11SixLargeElevenHalfIndexCounts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EarlySixLargeElevenHalfCases

open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
  (elevenSurvivors61390 mem_elevenSurvivors61390 additional_eleven_survivor_range)
open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve (nearSixteenElevenSurvivors)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open OMA.Erdos1052Z11FiveLargeElevenWitnesses (fiveLargeElevenWitnessRows)
open private halfIndexData from Erdos1052Z11FarSixteenElevenHalfIndexSieve

private theorem initial_eleven_window {t : ℕ} (ht : t ∈ elevenSurvivors)
    (hLo : 503 ≤ t) (hHi : t < 647) : t ∈ ([503, 521, 569, 587, 607, 613, 641] : List ℕ) := by
  change t ∈ ((halfIndexData.filter fun row => row.2 == 0).map Prod.fst).toFinset at ht
  obtain ⟨⟨q, d⟩, hRow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  obtain ⟨hRow, hRetained⟩ := List.mem_filter.mp hRow
  have hChecked : (halfIndexData.all fun row =>
      decide (row.2 = 0 → 503 ≤ row.1 → row.1 < 647 →
        row.1 ∈ ([503, 521, 569, 587, 607, 613, 641] : List ℕ))) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp hChecked (q, d) hRow))
    (beq_iff_eq.mp hRetained) hLo hHi

/-- Only two catalog entries remain in the window after the three exclusions. -/
theorem early_six_large_eleven_half_cases_after_503 {t : ℕ}
    (ht : t ∈ elevenSurvivors61390) (hLo : 503 ≤ t) (hHi : t < 647)
    (h503 : t ≠ 503) (h613 : t ≠ 613) (h641 : t ≠ 641) : t = 569 ∨ t = 607 := by
  rcases mem_elevenSurvivors61390.mp ht with hShort | hShort | hOld | hNew
  · omega
  · omega
  · obtain ⟨hNear, hExcluded⟩ := Finset.mem_sdiff.mp hOld
    have h521 : t ≠ 521 := by
      rintro rfl
      exact hExcluded (Finset.mem_insert_self _ _)
    have h587 : t ≠ 587 := by
      rintro rfl
      apply hExcluded
      apply Finset.mem_insert_of_mem
      change 587 ∈ (fiveLargeElevenWitnessRows.map Prod.fst).toFinset
      refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(587, 381977981701), ?_, rfl⟩)
      rw [fiveLargeElevenWitnessRows]
      repeat apply List.mem_append_left
      exact List.mem_cons_self
    have hNearMem : t ∈ nearSixteenElevenSurvivors := (Finset.mem_filter.mp hNear).1
    rw [nearSixteenElevenSurvivors] at hNearMem
    rcases Finset.mem_union.mp hNearMem with hInitial | hUpper
    · have hWindow := initial_eleven_window hInitial hLo hHi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hWindow
      omega
    · have hStart := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hUpper).1).1).1
      omega
  · have hStart := (additional_eleven_survivor_range hNew).1
    omega

#print axioms early_six_large_eleven_half_cases_after_503

end OMA.Erdos1052Z11EarlySixLargeElevenHalfCases
