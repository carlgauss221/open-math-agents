import Erdos1052Z11TerminalWindowNumericBase

namespace OMA.Erdos1052Z11ExtendedTerminalWindow

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11TerminalWindow
  (TerminalResidueRow TerminalRowCheck terminalSuccessorPrime terminal_row_sound)

def extendedAdmissibleParts (bases : List ℕ) (w cap : ℕ) : List ℕ :=
  ((bases.filter fun a => a ≤ cap).flatMap fun a =>
    ((List.range 28).map fun j => 11 ^ j * a).filter fun q =>
      q ≤ cap ∧ (2 ^ w % 3) * (q % 3) % 3 = 2)

private theorem extended_admissible_part_mem {bases : List ℕ} {w cap j A r : ℕ}
    (hj : j ≤ 27) (hA : A ∈ bases) (hCap : 11 ^ j * A ≤ cap)
    (hr : r = terminalSuccessorPrime w (11 ^ j * A)) (hPrime : r.Prime)
    (hMod : r % 3 = 1) : 11 ^ j * A ∈ extendedAdmissibleParts bases w cap := by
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
  have hBaseMem : A ∈ bases.filter (fun a => a ≤ cap) :=
    List.mem_filter.mpr ⟨hA, decide_eq_true hBaseCap⟩
  refine List.mem_flatMap.mpr ⟨A, hBaseMem,
    List.mem_filter.mpr ⟨?_, decide_eq_true ⟨hCap, hCongr⟩⟩⟩
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩

/-- A checked block excludes all primes from the displayed bases. -/
theorem extended_window_of_checked_rows {bases : List ℕ} {w j A r y d cap : ℕ}
    {rows : List TerminalResidueRow}
    (hCapEq : oddPartLimit2446 w = cap)
    (hCoverage : extendedAdmissibleParts bases w cap = rows.map Prod.fst)
    (hRows : (rows.all fun row => decide (TerminalRowCheck w row)) = true)
    (hj : j ≤ 27) (hA : A ∈ bases) (hCap : 11 ^ j * A ≤ oddPartLimit2446 w)
    (hr : r = 2 ^ w * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2446 = y * d) (hdMod : d % 14676 = 1) : False := by
  have hMem := extended_admissible_part_mem hj hA (hCapEq ▸ hCap) hr hPrime hMod
  rw [hCoverage] at hMem
  obtain ⟨row, hRow, hKey⟩ := List.mem_map.mp hMem
  apply terminal_row_sound (of_decide_eq_true (List.all_eq_true.mp hRows row hRow))
    _ hPrime hOrder hLink hProduct hdMod
  exact hr.trans (congrArg (terminalSuccessorPrime w) hKey.symm)

#print axioms extended_window_of_checked_rows

end OMA.Erdos1052Z11ExtendedTerminalWindow
