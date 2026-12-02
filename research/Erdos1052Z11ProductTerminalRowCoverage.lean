import Erdos1052Z11ProductTerminalChecks

namespace OMA.Erdos1052Z11ProductTerminalRowCoverage

open OMA.Erdos1052Z11ProductTerminalChecks (ProductTerminalWeightRow)

/-- A checked list indexed by a contiguous weight range covers every weight in that range. -/
theorem product_row_covered_of_range {rows : List ProductTerminalWeightRow}
    {check : ProductTerminalWeightRow → Bool} {start count w : ℕ}
    (hChecked : rows.all check = true)
    (hIndices : rows.map ProductTerminalWeightRow.weight = List.range' start count)
    (hLo : start ≤ w) (hHi : w < start + count) :
    ∃ row : ProductTerminalWeightRow, row.weight = w ∧ check row = true := by
  have hWeight : w ∈ List.range' start count := List.mem_range'_1.mpr ⟨hLo, hHi⟩
  obtain ⟨row, hRow, hKey⟩ := List.mem_map.mp (hIndices.symm ▸ hWeight)
  exact ⟨row, hKey, List.all_eq_true.mp hChecked row hRow⟩

end OMA.Erdos1052Z11ProductTerminalRowCoverage
