import Erdos1052Z11DividedLatticeData2974

namespace OMA.Erdos1052Z11DividedLatticeRows2974

open OMA.Erdos1052Z11DividedLatticeData2974

/-- A checked list indexed by a contiguous weight range covers every weight in it. -/
theorem divided_row_covered_of_range2974 {rows : List DividedTerminalWeightRow2974}
    {check : DividedTerminalWeightRow2974 → Bool} {start count w : ℕ}
    (hChecked : rows.all check = true)
    (hIndices : rows.map DividedTerminalWeightRow2974.weight = List.range' start count)
    (hLo : start ≤ w) (hHi : w < start + count) :
    ∃ row : DividedTerminalWeightRow2974, row.weight = w ∧ check row = true := by
  have hWeight : w ∈ List.range' start count := List.mem_range'_1.mpr ⟨hLo, hHi⟩
  obtain ⟨row, hRow, hKey⟩ := List.mem_map.mp (hIndices.symm ▸ hWeight)
  exact ⟨row, hKey, List.all_eq_true.mp hChecked row hRow⟩

end OMA.Erdos1052Z11DividedLatticeRows2974
