import Erdos1052Z11OddPartBoundsAt2446
import Erdos1052Z11TerminalComplementCRT
import Erdos1052Z11TerminalWindowNumericCatalogue
import Erdos1052Z11CompositeSeedBlocksThrough1294
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TerminalWindow

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11TerminalComplementCRT (no_supplier_of_complement_interval)
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294
open private squarePower from Erdos1052PrimeIndexCertificates

set_option exponentiation.threshold 5000

inductive TerminalWitness where
  | interval (inverse : ℕ)
  | factor (divisor : ℕ)
  | fermat

abbrev TerminalResidueRow : Type := ℕ × TerminalWitness

def terminalSuccessorPrime (w q : ℕ) : ℕ := 2 ^ w * q - 1

/-- The first nonnegative representative of the candidate complement's joint residue. -/
def terminalLeastComplement (r inverse : ℕ) : ℕ :=
  let first := (r - elevenSeed2446 % r) % r
  first + r * ((14676 + 1 - first % 14676) * inverse % 14676)

def TerminalRowCheck (w : ℕ) (row : TerminalResidueRow) : Prop :=
  let r := terminalSuccessorPrime w row.1
  match row.2 with
  | .interval inverse =>
      let least := terminalLeastComplement r inverse
      14676 < r ∧ least % 14676 = 1 ∧ (elevenSeed2446 + least) % r = 0 ∧
        least < r * 14676 ∧ elevenSeed2446 < (2 * r - 1) * least
  | .factor divisor => 1 < divisor ∧ divisor < r ∧ r % divisor = 0
  | .fermat => 2 < r ∧ FermatCheck r 2 4300

instance (w : ℕ) (row : TerminalResidueRow) : Decidable (TerminalRowCheck w row) := by
  obtain ⟨q, witness⟩ := row
  cases witness <;> simp only [TerminalRowCheck]
  all_goals first | infer_instance | (unfold FermatCheck; infer_instance)

theorem terminal_row_sound {w r y d : ℕ} {row : TerminalResidueRow}
    (hRow : TerminalRowCheck w row) (hr : r = terminalSuccessorPrime w row.1)
    (hPrime : r.Prime) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  subst r
  obtain ⟨q, witness⟩ := row
  cases witness with
  | interval inverse =>
      obtain ⟨hModLt, hLeastMod, hLeastResidue, hLeastLt, hNoFit⟩ := hRow
      exact no_supplier_of_complement_interval hPrime (by decide) hModLt hOrder hLink
        hProduct hdMod hLeastMod (Nat.dvd_of_mod_eq_zero hLeastResidue) hLeastLt hNoFit
  | factor divisor =>
      obtain ⟨hNonunit, hProper, hDiv⟩ := hRow
      exact (hPrime.eq_one_or_self_of_dvd divisor (Nat.dvd_of_mod_eq_zero hDiv)).elim
        hNonunit.ne' hProper.ne
  | fermat =>
      obtain ⟨hBaseLt, hFermat⟩ := hRow
      exact not_prime_of_fermat_check (by decide) hBaseLt hFermat hPrime

def terminalAdmissibleParts (w cap : ℕ) : List ℕ :=
  ((terminalComputedBases2446.filter fun a => a ≤ cap).flatMap fun a =>
    ((List.range 26).map fun j => 11 ^ j * a).filter fun q =>
      q ≤ cap ∧ (2 ^ w % 3) * (q % 3) % 3 = 2)

theorem terminal_admissible_part_mem {w cap j A r : ℕ} (hj : j ≤ 25)
    (hA : A ∈ terminalMultiplierBases2446) (hCap : 11 ^ j * A ≤ cap)
    (hr : r = terminalSuccessorPrime w (11 ^ j * A)) (hPrime : r.Prime)
    (hMod : r % 3 = 1) : 11 ^ j * A ∈ terminalAdmissibleParts w cap := by
  have hNZ : 1 ≤ 2 ^ w * (11 ^ j * A) := by
    have hTwo := hPrime.two_le
    change r = 2 ^ w * (11 ^ j * A) - 1 at hr
    omega
  have hSucc : 2 ^ w * (11 ^ j * A) = r + 1 := by
    rw [hr, terminalSuccessorPrime, Nat.sub_add_cancel hNZ]
  have hCongr : (2 ^ w % 3) * ((11 ^ j * A) % 3) % 3 = 2 := by
    rw [← Nat.mul_mod, hSucc, Nat.add_mod, hMod]
  have hBaseCap : A ≤ cap := by
    have hOne : 1 ≤ (11 : ℕ) ^ j := Nat.pow_pos (by decide)
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A hOne).trans hCap
  have hBaseMem : A ∈ terminalComputedBases2446.filter (fun a => a ≤ cap) :=
    List.mem_filter.mpr ⟨terminal_computed_base_mem_2446 hA, decide_eq_true hBaseCap⟩
  refine List.mem_flatMap.mpr ⟨A, hBaseMem,
    List.mem_filter.mpr ⟨?_, decide_eq_true ⟨hCap, hCongr⟩⟩⟩
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩

theorem terminal_window_of_checked_rows {w j A r y d cap : ℕ} {rows : List TerminalResidueRow}
    (hCapEq : oddPartLimit2446 w = cap)
    (hCoverage : terminalAdmissibleParts w cap = rows.map Prod.fst)
    (hRows : (rows.all fun row => decide (TerminalRowCheck w row)) = true)
    (hj : j ≤ 25) (hA : A ∈ terminalMultiplierBases2446)
    (hCap : 11 ^ j * A ≤ oddPartLimit2446 w)
    (hr : r = 2 ^ w * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  have hMem := terminal_admissible_part_mem hj hA (hCapEq ▸ hCap) hr hPrime hMod
  rw [hCoverage] at hMem
  obtain ⟨row, hRow, hKey⟩ := List.mem_map.mp hMem
  apply terminal_row_sound (of_decide_eq_true (List.all_eq_true.mp hRows row hRow))
    _ hPrime hOrder hLink hProduct hdMod
  exact hr.trans (congrArg (terminalSuccessorPrime w) hKey.symm)

#print axioms terminal_window_of_checked_rows

end OMA.Erdos1052Z11TerminalWindow
