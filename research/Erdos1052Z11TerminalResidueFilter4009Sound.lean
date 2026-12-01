import Erdos1052Z11TerminalResidueRows4009To4013
import Erdos1052Z11TerminalResidueRows4014To4017

namespace OMA.Erdos1052Z11TerminalResidueFilter4009

open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362)

/-- The bounded terminal has passed the residue test derived from its
normalized eleven-seed factorization. -/
theorem terminal_residue_fits4009 {w r q y d k : ℕ}
    (hw : 4009 ≤ w ∧ w ≤ 4017)
    (hr : 76 ≤ r) (hk : 2 ≤ k) (hy : y + 1 = k * r)
    (hY : elevenSeed2362 = y * d) (hq : r + 1 = 2 ^ w * q)
    (hResidue : 0 < elevenSeed2362 % 2 ^ w) : terminalResidueFits4009 w q := by
  refine terminal_residue_fits4009_of_row_checked ?_ hr hk hy hY hq hResidue
  by_cases hFirst : w ≤ 4013
  · exact List.all_eq_true.mp terminal_residue_rows_4009_to_4013 w
      (List.mem_range'.mpr ⟨w - 4009, by omega, by omega⟩)
  · exact List.all_eq_true.mp terminal_residue_rows_4014_to_4017 w
      (List.mem_range'.mpr ⟨w - 4014, by omega, by omega⟩)

#print axioms terminal_residue_fits4009

end OMA.Erdos1052Z11TerminalResidueFilter4009
