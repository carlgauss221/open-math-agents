import Erdos1052Z11NearSingleElevenDirectOverlap

namespace OMA.Erdos1052Z11NearSingleElevenOverlapMembership

open OMA.Erdos1052Z11NearElevenSmallDivisorData (nearElevenSmallDivisorRows)
open OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck (nearPrimeElevenIndexPass)
open OMA.Erdos1052Z11NearSingleElevenDirectOverlap
  (singleElevenDirectOverlap singleElevenIndexAllowed)

set_option Elab.async false

private theorem data_of_filtered_row_index (rows : List (ℕ × ℕ)) {t : ℕ}
    (ht : t ∈ (rows.filter (fun row => singleElevenIndexAllowed row.1)).map Prod.fst) :
    (191 ≤ t ∧ t ≤ 124933 ∧ nearPrimeElevenIndexPass t = true) ∧ t ∈ rows.map Prod.fst := by
  obtain ⟨row, hFiltered, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hRow, hAllowed⟩ := List.mem_filter.mp hFiltered
  change (decide (191 ≤ row.1 ∧ row.1 ≤ 124933) && nearPrimeElevenIndexPass row.1) = true at hAllowed
  obtain ⟨hBounds, hPass⟩ := Bool.and_eq_true_iff.mp hAllowed
  obtain ⟨hLo, hHi⟩ := of_decide_eq_true hBounds
  exact ⟨⟨hLo, hHi, hPass⟩, List.mem_map.mpr ⟨row, hRow, rfl⟩⟩

/-- An overlap index satisfies the successor tests and occurs in the direct-divisor table. -/
theorem data_of_single_eleven_direct_overlap {t : ℕ} (ht : t ∈ singleElevenDirectOverlap) :
    (191 ≤ t ∧ t ≤ 124933 ∧ nearPrimeElevenIndexPass t = true) ∧
      t ∈ nearElevenSmallDivisorRows.indices :=
  data_of_filtered_row_index nearElevenSmallDivisorRows.rows ht

#print axioms data_of_single_eleven_direct_overlap

end OMA.Erdos1052Z11NearSingleElevenOverlapMembership
