import Erdos1052Z11TerminalResidueRows4018To4023
import Erdos1052Z11TerminalResidueRows4024To4029
import Erdos1052Z11TerminalResidueRows4030To4035

namespace OMA.Erdos1052Z11TerminalResidueFilter4018

open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362)

/-- The bounded terminal has passed the residue test derived from its
normalized eleven-seed factorization. -/
theorem terminal_residue_fits4018 {w r q y d k : ℕ}
    (hw : 4018 ≤ w ∧ w ≤ 4035)
    (hr : 76 ≤ r) (hk : 2 ≤ k) (hy : y + 1 = k * r)
    (hY : elevenSeed2362 = y * d) (hq : r + 1 = 2 ^ w * q)
    (hResidue : 0 < elevenSeed2362 % 2 ^ w) : terminalResidueFits4018 w q := by
  refine terminal_residue_fits4018_of_row_checked ?_ hr hk hy hY hq hResidue
  by_cases hFirst : w ≤ 4023
  · exact List.all_eq_true.mp terminal_residue_rows_4018_to_4023 w
      (List.mem_range'.mpr ⟨w - 4018, by omega, by omega⟩)
  by_cases hSecond : w ≤ 4029
  · exact List.all_eq_true.mp terminal_residue_rows_4024_to_4029 w
      (List.mem_range'.mpr ⟨w - 4024, by omega, by omega⟩)
  · exact List.all_eq_true.mp terminal_residue_rows_4030_to_4035 w
      (List.mem_range'.mpr ⟨w - 4030, by omega, by omega⟩)

#print axioms terminal_residue_fits4018

end OMA.Erdos1052Z11TerminalResidueFilter4018
