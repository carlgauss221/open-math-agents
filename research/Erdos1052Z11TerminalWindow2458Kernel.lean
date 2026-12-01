import Erdos1052Z11NearTailSmallBinarySeedCheck2446Kernel
import Erdos1052Z11OddPartBoundsAt2458And2558
import Erdos1052Z11TerminalComplementCRT
import Erdos1052Z11CompositeSeedBlocksThrough1294
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2458 oddPartLimit2458)
open OMA.Erdos1052Z11TerminalComplementCRT (no_supplier_of_complement_interval)
open OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
  (checkNearTailPowers2446 check_near_tail_powers_sound2446)
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294
open private squarePower from Erdos1052PrimeIndexCertificates

inductive TerminalWitness2458 where
  | interval (inverse : ℕ)
  | factor (divisor : ℕ)
  | fermat (base : ℕ)

def terminalSuccessorPrime2458 (w q : ℕ) : ℕ := 2 ^ w * q - 1

/-- The least candidate complement in the joint residue class. -/
def terminalLeastComplement2458 (r inverse : ℕ) : ℕ :=
  let first := (r - elevenSeed2458 % r) % r
  first + r * ((14748 + 1 - first % 14748) * inverse % 14748)

/-- The default inverse is checked through the resulting complement. -/
def terminalInverse2458 (r : ℕ) : ℕ := squarePower 14748 (r % 14748) 13 4911

def terminalWitness2458 (w q : ℕ) (overrides : List (ℕ × TerminalWitness2458)) :
    TerminalWitness2458 :=
  ((overrides.find? fun row => row.1 == q).map Prod.snd).getD
    (.interval (terminalInverse2458 (terminalSuccessorPrime2458 w q)))

private def OrdinaryTerminalRow2458 (w q : ℕ) (witness : TerminalWitness2458) : Prop :=
  let r := terminalSuccessorPrime2458 w q
  match witness with
  | .interval inverse =>
      let least := terminalLeastComplement2458 r inverse
      14748 < r ∧ least % 14748 = 1 ∧ (elevenSeed2458 + least) % r = 0 ∧
        least < r * 14748 ∧ elevenSeed2458 < (2 * r - 1) * least
  | .factor divisor => 1 < divisor ∧ divisor < r ∧ r % divisor = 0
  | .fermat base => 0 < base ∧ base < r ∧ FermatCheck r base 4350

private instance (w q : ℕ) (witness : TerminalWitness2458) :
    Decidable (OrdinaryTerminalRow2458 w q witness) := by
  cases witness <;> simp only [OrdinaryTerminalRow2458]
  all_goals first | infer_instance | (unfold FermatCheck; infer_instance)

private theorem ordinary_terminal_row_impossible2458 {w q r y d : ℕ}
    {witness : TerminalWitness2458}
    (hRow : OrdinaryTerminalRow2458 w q witness)
    (hr : r = terminalSuccessorPrime2458 w q)
    (hPrime : r.Prime) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) : False := by
  subst r
  cases witness with
  | interval inverse =>
      obtain ⟨hModLt, hLeastMod, hLeastResidue, hLeastLt, hNoFit⟩ := hRow
      exact no_supplier_of_complement_interval hPrime (by decide) hModLt hOrder hLink
        hProduct hdMod hLeastMod (Nat.dvd_of_mod_eq_zero hLeastResidue) hLeastLt hNoFit
  | factor divisor =>
      obtain ⟨hNonunit, hProper, hDiv⟩ := hRow
      exact (hPrime.eq_one_or_self_of_dvd divisor (Nat.dvd_of_mod_eq_zero hDiv)).elim
        hNonunit.ne' hProper.ne
  | fermat base =>
      obtain ⟨hBasePos, hBaseLt, hFermat⟩ := hRow
      exact not_prime_of_fermat_check hBasePos hBaseLt hFermat hPrime

private def checkTerminalOddPart2458 (w : ℕ) (overrides : List (ℕ × TerminalWitness2458))
    (q : ℕ) : Bool :=
  if (2 ^ w % 3) * (q % 3) % 3 = 2 then
    decide ((w = 4198 ∧ q = 1331) ∨ OrdinaryTerminalRow2458 w q (terminalWitness2458 w q overrides))
  else true

/-- Check the admissible powers of eleven on each base up to the odd-part bound. -/
def checkTerminalBases2458 (w cap : ℕ) (overrides : List (ℕ × TerminalWitness2458))
    (bases : List ℕ) : Bool :=
  bases.all (checkNearTailPowers2446 cap 11 (checkTerminalOddPart2458 w overrides) 38)

/-- A checked block leaves only the exceptional weight and odd part. -/
theorem terminal_window_2458_of_checked_block
    {bases : List ℕ} {w cap j A r y d : ℕ} {overrides : List (ℕ × TerminalWitness2458)}
    (hCapEq : oddPartLimit2458 w = cap)
    (hChecked : checkTerminalBases2458 w cap overrides bases = true)
    (hj : j ≤ 37) (hA : A ∈ bases) (hCap : 11 ^ j * A ≤ oddPartLimit2458 w)
    (hr : r = 2 ^ w * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2458 = y * d) (hdMod : d % 14748 = 1) :
    w = 4198 ∧ 11 ^ j * A = 1331 := by
  have hNZ : 1 ≤ 2 ^ w * (11 ^ j * A) := by
    have hTwo := hPrime.two_le
    omega
  have hSucc : 2 ^ w * (11 ^ j * A) = r + 1 := by
    rw [hr, Nat.sub_add_cancel hNZ]
  have hCongr : (2 ^ w % 3) * ((11 ^ j * A) % 3) % 3 = 2 := by
    rw [← Nat.mul_mod, hSucc, Nat.add_mod, hMod]
  have hTest := check_near_tail_powers_sound2446 (by decide)
    (List.all_eq_true.mp hChecked A hA) (show j < 38 by omega) (hCapEq ▸ hCap)
  rw [checkTerminalOddPart2458, if_pos hCongr] at hTest
  rcases of_decide_eq_true hTest with hException | hOrdinary
  · exact hException
  · exact (ordinary_terminal_row_impossible2458 hOrdinary hr hPrime hOrder hLink hProduct hdMod).elim

#print axioms terminal_window_2458_of_checked_block

end OMA.Erdos1052Z11TerminalWindowAt2458
