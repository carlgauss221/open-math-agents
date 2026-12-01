import Erdos1052Z11SixLargeElevenHalfIndexCounts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeElevenCatalogThrough1726

open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
  (elevenSurvivors61390 mem_elevenSurvivors61390 additional_eleven_survivor_range)
open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve (nearSixteenElevenSurvivors)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open private halfIndexData from Erdos1052Z11FarSixteenElevenHalfIndexSieve

/-- The eleven half-index catalog has seven possibilities from 787 through 863. -/
theorem six_large_eleven_half_cases_through_863 {t : ℕ}
    (ht : t ∈ elevenSurvivors61390) (hLo : 787 ≤ t) (hHi : t ≤ 863) :
    t = 787 ∨ t = 811 ∨ t = 823 ∨ t = 827 ∨ t = 829 ∨ t = 839 ∨ t = 863 := by
  rcases mem_elevenSurvivors61390.mp ht with hShort | hShort | hOld | hNew
  · omega
  · omega
  · have hNear : t ∈ nearSixteenElevenSurvivors :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hOld).1).1
    rw [nearSixteenElevenSurvivors] at hNear
    rcases Finset.mem_union.mp hNear with hInitial | hUpper
    · change t ∈ ((halfIndexData.filter fun row => row.2 == 0).map Prod.fst).toFinset at hInitial
      obtain ⟨⟨q, d⟩, hRow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hInitial)
      obtain ⟨hRow, hRetained⟩ := List.mem_filter.mp hRow
      have hChecked : (halfIndexData.all fun row =>
          decide (row.2 = 0 → 787 ≤ row.1 → row.1 ≤ 863 →
            row.1 = 787 ∨ row.1 = 811 ∨ row.1 = 823 ∨ row.1 = 827 ∨
              row.1 = 829 ∨ row.1 = 839 ∨ row.1 = 863)) = true := by decide +kernel
      exact (of_decide_eq_true (List.all_eq_true.mp hChecked (q, d) hRow))
        (beq_iff_eq.mp hRetained) hLo hHi
    · have hStart := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hUpper).1).1).1
      omega
  · have hStart := (additional_eleven_survivor_range hNew).1
    omega

#print axioms six_large_eleven_half_cases_through_863

end OMA.Erdos1052Z11SixLargeElevenCatalogThrough1726
