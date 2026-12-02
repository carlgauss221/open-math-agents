import Erdos1052Z11LatticeRows2558WithSmallData

namespace OMA.Erdos1052Z11LatticeRows2558WithSmall

open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2558 oddPartLimit2558)
open OMA.Erdos1052Z11TerminalLatticeLimits2558
  (smallSuccessorProductLimit2558 terminalProductLimit2558 elevenSeedHighWeight2558)

/-- The bounds and residue exclusion for a positive small eleven-seed factor count. -/
theorem terminal_lattice_with_small_at_2558 {j w : ℕ} (hjLo : 1 ≤ j) (hjHi : j ≤ 2)
    (hwLo : if j = 1 then 4196 ≤ w else 4321 ≤ w) (hwHi : w ≤ 4389) :
    ∃ u v : ℕ, 0 < elevenSeed2558 % 2 ^ w ∧
      smallSuccessorProductLimit2558 < 2 ^ (4930 - w) * 11 ^ (u + 1) ∧
      oddPartLimit2558 w < 11 ^ (v + 1) ∧
      (∀ {t q s : ℕ}, 0 < t → 0 < q → q ≤ oddPartLimit2558 w →
        t * q ≤ terminalProductLimit2558 w → s ≤ 10 ^ (45 * j) →
        ((11 ^ elevenSeedHighWeight2558 j u v ∣ elevenSeed2558 / 2 ^ w + t) ∨
          Int.ModEq (11 ^ elevenSeedHighWeight2558 j u v)
            ((2 ^ w : ℤ) * ((t : ℤ) * (q : ℤ)) - ((elevenSeed2558 % 2 ^ w : ℕ) : ℤ) * (q : ℤ) +
              (s : ℤ) * (q : ℤ) - (t : ℤ))
            ((elevenSeed2558 / 2 ^ w : ℕ) : ℤ)) → False) := by
  obtain ⟨u, v, l, a, b, hRow⟩ := terminal_lattice_row_at_2558_with_small hjLo hjHi hwLo hwHi
  refine ⟨u, v, hRow.1, hRow.2.1, hRow.2.2.1, ?_⟩
  intro t q s _ hq hqBound hProduct hs hCase
  exact terminal_lattice_false_of_checked_row2558 hRow hq hqBound hProduct hs hCase

#print axioms terminal_lattice_with_small_at_2558

end OMA.Erdos1052Z11LatticeRows2558WithSmall
