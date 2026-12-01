import Erdos1052Z11SingleNonseedCandidatesAt2446Data
import Erdos1052Z11OddPartBoundsAt2446
import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11CompositeSeedBlocksThrough1294
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleNonseedCandidatesAt2446

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11OddPartBoundsAt2446 (oddPartLimit2446 odd_part_limit_at_2446)
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 7000

/-- The nonseed value corresponding to a binary valuation and an odd part. -/
def nonseedValue2446 (w q : ℕ) : ℕ := 2 ^ w * q - 1

private def boundedOddPartExpressions : List ℕ :=
  ((List.range 19).flatMap fun j => farTwoFreeMultiplierList.map (11 ^ j * ·)).filter
    (fun q => decide (q ≤ 22644518167181855207))

private theorem bounded_odd_part_expressions_eq :
    boundedOddPartExpressions = boundedOddParts2446 := by
  decide +kernel

/-- The exact residue bound and the required class modulo three filter the catalog. -/
def candidateOddParts2446 (w : ℕ) : List ℕ :=
  boundedOddParts2446.filter fun q =>
    decide (q ≤ oddPartLimit2446 w ∧ nonseedValue2446 w q % 3 = 1)

theorem odd_part_mem_candidates_at_2446 {w j A : ℕ}
    (hLo : 4196 ≤ w) (hHi : w ≤ 4228) (hj : j ≤ 18)
    (hA : A ∈ farTwoFreeMultiplierList) (hQ : 11 ^ j * A ≤ oddPartLimit2446 w)
    (hMod : nonseedValue2446 w (11 ^ j * A) % 3 = 1) :
    11 ^ j * A ∈ candidateOddParts2446 w := by
  have hBound : 11 ^ j * A ≤ 22644518167181855207 :=
    hQ.trans (odd_part_limit_at_2446 hLo hHi).2
  have hMem : 11 ^ j * A ∈ boundedOddPartExpressions :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨A, hA, rfl⟩⟩, decide_eq_true hBound⟩
  rw [bounded_odd_part_expressions_eq] at hMem
  exact List.mem_filter.mpr ⟨hMem, decide_eq_true ⟨hQ, hMod⟩⟩

/-- Odd parts classified by a listed witness or by the surviving pair. -/
def classifiedOddParts2446 (w : ℕ) : List ℕ :=
  (smallDivisorWitnesses2446 w).map Prod.fst ++
    fermatWitnesses2446.filterMap (fun row => if row.1 = w then some row.2.1 else none) ++
    (if w = 4198 then [1331] else [])

def nonseedCoverage2446 (w : ℕ) : Bool :=
  (candidateOddParts2446 w).all (classifiedOddParts2446 w).contains

def smallDivisorCheck2446 (w : ℕ) : Bool :=
  (smallDivisorWitnesses2446 w).all fun row =>
    decide (1 < row.2 ∧ row.2 < nonseedValue2446 w row.1 ∧
      nonseedValue2446 w row.1 % row.2 = 0)

theorem nonseed_not_prime_of_small_divisor {w q d : ℕ}
    (hCheck : smallDivisorCheck2446 w = true)
    (hRow : (q, d) ∈ smallDivisorWitnesses2446 w) :
    ¬ (nonseedValue2446 w q).Prime := by
  obtain ⟨hOne, hLess, hRem⟩ := of_decide_eq_true (List.all_eq_true.mp hCheck (q, d) hRow)
  change 1 < d at hOne
  change d < nonseedValue2446 w q at hLess
  intro hPrime
  have hDvd := Nat.dvd_iff_mod_eq_zero.mpr hRem
  exact (hPrime.eq_one_or_self_of_dvd d hDvd).elim (fun hEq => hOne.ne hEq.symm) hLess.ne

def fermatRowGood2446 (row : ℕ × ℕ × ℕ) : Prop :=
  let r := nonseedValue2446 row.1 row.2.1
  0 < row.2.2 ∧ row.2.2 < r ∧ FermatCheck r row.2.2 4261

instance (row : ℕ × ℕ × ℕ) : Decidable (fermatRowGood2446 row) := by
  unfold fermatRowGood2446 FermatCheck
  infer_instance

theorem nonseed_not_prime_of_fermat_row {w q a : ℕ}
    (hCheck : fermatWitnesses2446.all (fun row => decide (fermatRowGood2446 row)) = true)
    (hRow : (w, q, a) ∈ fermatWitnesses2446) : ¬ (nonseedValue2446 w q).Prime := by
  obtain ⟨hPos, hLess, hFermat⟩ : fermatRowGood2446 (w, q, a) :=
    of_decide_eq_true (List.all_eq_true.mp hCheck (w, q, a) hRow)
  exact not_prime_of_fermat_check hPos hLess hFermat

/-- Check classification and all small divisors in a consecutive valuation block. -/
def nonseedCoverageRange2446 (start count : ℕ) : Bool :=
  (List.range' start count).all fun w => nonseedCoverage2446 w && smallDivisorCheck2446 w

theorem nonseed_coverage_range_append {start n m : ℕ}
    (hFirst : nonseedCoverageRange2446 start n = true)
    (hSecond : nonseedCoverageRange2446 (start + n) m = true) :
    nonseedCoverageRange2446 start (n + m) = true := by
  unfold nonseedCoverageRange2446 at *
  rw [← List.range'_append_1, List.all_append, hFirst, hSecond]
  rfl

end OMA.Erdos1052Z11SingleNonseedCandidatesAt2446
