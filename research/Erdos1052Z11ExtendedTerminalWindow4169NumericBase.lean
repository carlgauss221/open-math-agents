import Erdos1052Z11TerminalWindowNumericBase

namespace OMA.Erdos1052Z11ExtendedTerminalWindow4169

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11TerminalWindow
  (TerminalWitness TerminalResidueRow TerminalRowCheck terminalSuccessorPrime terminal_row_sound)
open private squarePower from Erdos1052PrimeIndexCertificates

/-- Compute the default inverse candidate modulo the seed modulus. Its use is
certified by the same row check as the explicit witnesses. -/
def terminalInverse4169 (r : ℕ) : ℕ := squarePower 14676 (r % 14676) 13 4887

def terminalRow4169 (w q : ℕ) (overrides : List TerminalResidueRow) : TerminalResidueRow :=
  (q, ((overrides.find? fun row => row.1 == q).map Prod.snd).getD
    (.interval (terminalInverse4169 (terminalSuccessorPrime w q))))

/-- After the current odd part exceeds the cap, all later powers of eleven do too. -/
def checkTerminalPowers4169 (w cap : ℕ) (overrides : List TerminalResidueRow) :
    ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, q =>
      if q ≤ cap then
        (if (2 ^ w % 3) * (q % 3) % 3 = 2 then
          decide (TerminalRowCheck w (terminalRow4169 w q overrides))
        else true) &&
          checkTerminalPowers4169 w cap overrides fuel (11 * q)
      else true

def checkExtendedTerminalBases4169 (w cap : ℕ) (overrides : List TerminalResidueRow)
    (bases : List ℕ) : Bool := bases.all (checkTerminalPowers4169 w cap overrides 35)

private theorem check_terminal_powers_sound_4169
    {w cap fuel j A : ℕ} {overrides : List TerminalResidueRow}
    (hChecked : checkTerminalPowers4169 w cap overrides fuel A = true) (hj : j < fuel)
    (hCap : 11 ^ j * A ≤ cap) (hCongr : (2 ^ w % 3) * ((11 ^ j * A) % 3) % 3 = 2) :
    TerminalRowCheck w (terminalRow4169 w (11 ^ j * A) overrides) := by
  induction fuel generalizing j A with
  | zero => omega
  | succ fuel ih =>
      have hOne : 1 ≤ (11 : ℕ) ^ j := Nat.pow_pos (by decide)
      have hBaseCap : A ≤ cap := by
        simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hOne).trans hCap
      rw [checkTerminalPowers4169, if_pos hBaseCap, Bool.and_eq_true] at hChecked
      cases j with
      | zero =>
          simp only [pow_zero, Nat.one_mul] at hCongr ⊢
          rw [if_pos hCongr] at hChecked
          exact of_decide_eq_true hChecked.1
      | succ j =>
          simp only [pow_succ, Nat.mul_assoc] at hCap hCongr ⊢
          exact ih hChecked.2 (by omega) hCap hCongr

/-- A covered base and a fully checked block exclude the proposed supplier. -/
theorem extended_terminal_window_4169_of_checked_block
    {bases : List ℕ} {w cap j A r y d : ℕ} {overrides : List TerminalResidueRow}
    (hCapEq : oddPartLimit2446 w = cap)
    (hChecked : checkExtendedTerminalBases4169 w cap overrides bases = true)
    (hj : j ≤ 34) (hA : A ∈ bases) (hCap : 11 ^ j * A ≤ oddPartLimit2446 w)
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
    (show j < 35 by omega) (hCapEq ▸ hCap) hCongr
  exact terminal_row_sound hRow hr hPrime hOrder hLink hProduct hdMod

#print axioms extended_terminal_window_4169_of_checked_block

end OMA.Erdos1052Z11ExtendedTerminalWindow4169
