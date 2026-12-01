import Erdos1052Z11TerminalLatticeChecks2458Data

namespace OMA.Erdos1052Z11TerminalLatticeChecks2458

open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2458 oddPartLimit2458)

/-- The remainder is positive and the odd part fits below eleven to the
106th power in the entire low-weight window. -/
theorem terminal_lattice_bounds_at_2458 {w : ℕ} (hLo : 4067 ≤ w) (hHi : w ≤ 4185) :
    0 < elevenSeed2458 % 2 ^ w ∧ oddPartLimit2458 w < 11 ^ 106 := by
  obtain ⟨_, _, _, hCheck⟩ := terminal_lattice_row_at_2458 hLo hHi
  exact ⟨hCheck.1, hCheck.2.1⟩

/-- Both large eleven-weight supplier alternatives contradict the
checked terminal lattice certificate. -/
theorem terminal_lattice_false_at_2458 {w t q : ℕ} (hLo : 4067 ≤ w) (hHi : w ≤ 4185)
    (ht : 0 < t) (hq : 0 < q)
    (hProduct : t * q ≤ 4 * elevenSeed2458 / (2 ^ w) ^ 2 + oddPartLimit2458 w)
    (hCase : (11 ^ 344 ∣ elevenSeed2458 / 2 ^ w + t) ∨
      Int.ModEq (11 ^ 344)
        ((2 ^ w : ℤ) * (t * q) + (1 - ((elevenSeed2458 % 2 ^ w : ℕ) : ℤ)) * q - t)
        ((elevenSeed2458 / 2 ^ w : ℕ) : ℤ)) : False := by
  obtain ⟨_, _, _, hCheck⟩ := terminal_lattice_row_at_2458 hLo hHi
  exact terminal_lattice_false_of_checked_row2458 hCheck ht hq hProduct hCase

#print axioms terminal_lattice_bounds_at_2458
#print axioms terminal_lattice_false_at_2458

end OMA.Erdos1052Z11TerminalLatticeChecks2458
