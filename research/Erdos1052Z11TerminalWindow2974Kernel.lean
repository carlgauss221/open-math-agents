import Erdos1052Z11TerminalWindow2458Kernel
import Erdos1052Z11SingleNonseedWeightCut2974AtTwenty
import Erdos1052Z11FarNineCatalogData

namespace OMA.Erdos1052Z11TerminalWindow2974

open OMA.Erdos1052Z11SingleNonseedWeightCut2974AtTwenty (elevenSeed2974)
open OMA.Erdos1052Z11TerminalComplementCRT (no_supplier_of_complement_interval)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
  (checkNearTailPowers2446 check_near_tail_powers_sound2446)
open OMA.Erdos1052Z11TerminalWindowAt2458 (TerminalWitness2458 terminalSuccessorPrime2458)
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

private def leastComplement2974 (r inverse : ℕ) : ℕ :=
  let first := (r - elevenSeed2974 % r) % r
  first + r * ((17844 + 1 - first % 17844) * inverse % 17844)

private def terminalWitness2974 (q : ℕ) (witnesses : List (ℕ × TerminalWitness2458)) :
    TerminalWitness2458 :=
  ((witnesses.find? fun row => row.1 == q).map Prod.snd).getD (.factor 1)

private def OrdinaryTerminalRow2974 (w q : ℕ) (witness : TerminalWitness2458) : Prop :=
  let r := terminalSuccessorPrime2458 w q
  match witness with
  | .interval inverse =>
      let least := leastComplement2974 r inverse
      17844 < r ∧ least % 17844 = 1 ∧ (elevenSeed2974 + least) % r = 0 ∧
        least < r * 17844 ∧ elevenSeed2974 < (2 * r - 1) * least
  | .factor divisor => 1 < divisor ∧ divisor < r ∧ r % divisor = 0
  | .fermat base => 0 < base ∧ base < r ∧ FermatCheck r base 5300

private instance (w q : ℕ) (witness : TerminalWitness2458) :
    Decidable (OrdinaryTerminalRow2974 w q witness) := by
  cases witness <;> simp only [OrdinaryTerminalRow2974]
  all_goals first | infer_instance | (unfold FermatCheck; infer_instance)

private theorem ordinary_terminal_row_impossible2974 {w q r y d : ℕ}
    {witness : TerminalWitness2458}
    (hRow : OrdinaryTerminalRow2974 w q witness)
    (hr : r = terminalSuccessorPrime2458 w q)
    (hPrime : r.Prime) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2974 = y * d) (hdMod : d % 17844 = 1) : False := by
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

private def checkTerminalOddPart2974 (w : ℕ) (witnesses : List (ℕ × TerminalWitness2458))
    (q : ℕ) : Bool :=
  if (2 ^ w % 3) * (q % 3) % 3 = 2 then
    decide ((w = 5111 ∧ q = 14641) ∨ OrdinaryTerminalRow2974 w q (terminalWitness2974 q witnesses))
  else true

/-- Check the first nineteen powers of eleven on each core base, stopping
at the row's bound on the odd part. -/
def checkTerminalBases2974 (w cap : ℕ) (witnesses : List (ℕ × TerminalWitness2458)) : Bool :=
  farTwoFreeMultiplierList.all (checkNearTailPowers2446 cap 11 (checkTerminalOddPart2974 w witnesses) 19)

/-- A checked row leaves only the exceptional weight and odd part. -/
theorem terminal_window_2974_of_checked_row
    {w cap j A r y d : ℕ} {witnesses : List (ℕ × TerminalWitness2458)}
    (hChecked : checkTerminalBases2974 w cap witnesses = true)
    (hj : j ≤ 18) (hA : A ∈ farTwoFreeMultiplierList) (hCap : 11 ^ j * A ≤ cap)
    (hr : r = 2 ^ w * (11 ^ j * A) - 1) (hPrime : r.Prime)
    (hMod : r % 3 = 1) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProduct : elevenSeed2974 = y * d) (hdMod : d % 17844 = 1) :
    w = 5111 ∧ 11 ^ j * A = 14641 := by
  have hNZ : 1 ≤ 2 ^ w * (11 ^ j * A) := by
    have hTwo := hPrime.two_le
    omega
  have hSucc : 2 ^ w * (11 ^ j * A) = r + 1 := by
    rw [hr, Nat.sub_add_cancel hNZ]
  have hCongr : (2 ^ w % 3) * ((11 ^ j * A) % 3) % 3 = 2 := by
    rw [← Nat.mul_mod, hSucc, Nat.add_mod, hMod]
  have hTest := check_near_tail_powers_sound2446 (by decide)
    (List.all_eq_true.mp hChecked A hA) (show j < 19 by omega) hCap
  rw [checkTerminalOddPart2974, if_pos hCongr] at hTest
  rcases of_decide_eq_true hTest with hException | hOrdinary
  · exact hException
  · exact (ordinary_terminal_row_impossible2974 hOrdinary hr hPrime hOrder hLink hProduct hdMod).elim

#print axioms terminal_window_2974_of_checked_row

end OMA.Erdos1052Z11TerminalWindow2974
