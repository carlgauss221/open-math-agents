import Erdos1052Z11SixLargeElevenHalfIndexSieve
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11SixLargeElevenCatalogAfter2764

open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
  (elevenSurvivors61390 mem_elevenSurvivors61390 additional_eleven_survivor_range)
open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve
  (nearSixteenElevenSurvivors nearUpperElevenExcluded)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)

private theorem prime_cases {t : ℕ} (hPrime : t.Prime) (hLo : 1382 ≤ t)
    (hHi : t < 1447) :
    t = 1399 ∨ t = 1409 ∨ t = 1423 ∨ t = 1427 ∨ t = 1429 ∨ t = 1433 ∨ t = 1439 := by
  interval_cases t <;> norm_num at hPrime <;> norm_num

private theorem excluded_of_page_zero {row : ℕ × ℕ}
    (hRow : row ∈ OMA.Erdos1052Z11NearElevenWitnessPage0.rows) :
    row.1 ∈ nearUpperElevenExcluded := by
  change row.1 ∈ (OMA.Erdos1052Z11NearElevenWitnessCardinality.upperWitnessRows.map Prod.fst).toFinset
  refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨row, ?_, rfl⟩)
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hRow))))

/-- The first member of the six-large catalog after the closed window is at least 1447. -/
theorem six_large_eleven_half_ge_1447 {t : ℕ}
    (ht : t ∈ elevenSurvivors61390) (hLo : 1382 ≤ t) : 1447 ≤ t := by
  by_contra! hHi
  rcases mem_elevenSurvivors61390.mp ht with hShort | hShort | hOld | hNew
  · omega
  · omega
  · have hNear : t ∈ nearSixteenElevenSurvivors :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hOld).1).1
    rcases Finset.mem_union.mp hNear with hInitial | hUpper
    · have hBelow : ∀ s ∈ elevenSurvivors, s < 1382 := by decide +kernel
      exact (hBelow t hInitial).not_ge hLo
    · obtain ⟨hPrimeMem, hExcluded⟩ := Finset.mem_sdiff.mp hUpper
      have hPrime := (Finset.mem_filter.mp hPrimeMem).2
      apply hExcluded
      rcases prime_cases hPrime hLo hHi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact excluded_of_page_zero (row := (1399, 67153)) (by decide +kernel)
      · exact excluded_of_page_zero (row := (1409, 11273)) (by decide +kernel)
      · exact excluded_of_page_zero (row := (1423, 5693)) (by decide +kernel)
      · exact excluded_of_page_zero (row := (1427, 237915149)) (by decide +kernel)
      · exact excluded_of_page_zero (row := (1429, 5717)) (by decide +kernel)
      · exact excluded_of_page_zero (row := (1433, 28661)) (by decide +kernel)
      · exact excluded_of_page_zero (row := (1439, 755072081)) (by decide +kernel)
  · have hStart := (additional_eleven_survivor_range hNew).1
    omega

#print axioms six_large_eleven_half_ge_1447

end OMA.Erdos1052Z11SixLargeElevenCatalogAfter2764
