import Erdos1052Z11ExtendedTerminalWindow4169NumericBase

namespace OMA.Erdos1052Z11PairCoreTerminalWindow

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11TerminalWindow (TerminalResidueRow terminal_row_sound)
open OMA.Erdos1052Z11ExtendedTerminalWindow4169 (checkTerminalPowers4169)
open private check_terminal_powers_sound_4169 from Erdos1052Z11ExtendedTerminalWindow4169NumericBase

/-- Run the terminal row checker through all 38 possible exponents of eleven. -/
def checkPairCoreTerminalBases2446 (w cap : ℕ) (overrides : List TerminalResidueRow)
    (bases : List ℕ) : Bool := bases.all (checkTerminalPowers4169 w cap overrides 38)

/-- A covered base and a checked block exclude the proposed supplier. -/
theorem pair_core_terminal_window_of_checked_block
    {bases : List ℕ} {w cap j A r y d : ℕ} {overrides : List TerminalResidueRow}
    (hCapEq : oddPartLimit2446 w = cap)
    (hChecked : checkPairCoreTerminalBases2446 w cap overrides bases = true)
    (hj : j ≤ 37) (hA : A ∈ bases) (hCap : 11 ^ j * A ≤ oddPartLimit2446 w)
    (hr : r = 2 ^ w * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  have hNZ : 1 ≤ 2 ^ w * (11 ^ j * A) := by
    have hTwo := hPrime.two_le
    omega
  have hSucc : 2 ^ w * (11 ^ j * A) = r + 1 := by
    rw [hr, Nat.sub_add_cancel hNZ]
  have hCongr : (2 ^ w % 3) * ((11 ^ j * A) % 3) % 3 = 2 := by
    rw [← Nat.mul_mod, hSucc, Nat.add_mod, hMod]
  have hRow := check_terminal_powers_sound_4169 (List.all_eq_true.mp hChecked A hA)
    (show j < 38 by omega) (hCapEq ▸ hCap) hCongr
  exact terminal_row_sound hRow hr hPrime hOrder hLink hProduct hdMod

#print axioms pair_core_terminal_window_of_checked_block

end OMA.Erdos1052Z11PairCoreTerminalWindow
