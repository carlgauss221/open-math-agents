import Erdos1052Z11SixLargeElevenHalfIndexCounts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeElevenCatalogBelow2362

open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
  (elevenSurvivors61390 mem_elevenSurvivors61390 additional_eleven_survivor_range)
open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve (nearSixteenElevenSurvivors)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open private halfIndexData from Erdos1052Z11FarSixteenElevenHalfIndexSieve

/-- There are four possible surviving eleven half-indices in the interval
from 953 inclusive to 1181 exclusive. -/
theorem six_large_eleven_half_cases_between_953_and_1181 {t : ℕ}
    (ht : t ∈ elevenSurvivors61390) (hLo : 953 ≤ t) (hHi : t < 1181) :
    t = 953 ∨ t = 977 ∨ t = 1061 ∨ t = 1097 := by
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
          decide (row.2 = 0 → 953 ≤ row.1 → row.1 < 1181 →
            row.1 = 953 ∨ row.1 = 977 ∨ row.1 = 1061 ∨ row.1 = 1097)) = true := by
        decide +kernel
      exact (of_decide_eq_true (List.all_eq_true.mp hChecked (q, d) hRow))
        (beq_iff_eq.mp hRetained) hLo hHi
    · have hStart := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hUpper).1).1).1
      omega
  · have hStart := (additional_eleven_survivor_range hNew).1
    omega

#print axioms six_large_eleven_half_cases_between_953_and_1181

end OMA.Erdos1052Z11SixLargeElevenCatalogBelow2362
