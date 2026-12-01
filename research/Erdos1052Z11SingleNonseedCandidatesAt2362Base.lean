import Erdos1052Z11SingleNonseedCandidatesAt2362Data
import Erdos1052Z11OddPartBoundsAt2362
import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11CompositeSeedBlocksThrough1294
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleNonseedCandidatesAt2362

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (oddPartLimit2362 odd_part_limit_at_2362)
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 7000

/-- The nonseed value corresponding to a binary valuation and an odd part. -/
def nonseedValue2362 (w q : ℕ) : ℕ := 2 ^ w * q - 1

private def boundedOddPartExpressions : List ℕ :=
  ((List.range 18).flatMap fun j => farTwoFreeMultiplierList.map (11 ^ j * ·)).filter
    (fun q => decide (q ≤ 3170173119186403184))

private theorem bounded_odd_part_expressions_eq :
    boundedOddPartExpressions = boundedOddParts2362 := by
  decide +kernel

/-- The exact residue bound and the required class modulo three filter the catalog. -/
def candidateOddParts2362 (w : ℕ) : List ℕ :=
  boundedOddParts2362.filter fun q =>
    decide (q ≤ oddPartLimit2362 w ∧ nonseedValue2362 w q % 3 = 1)

theorem odd_part_mem_candidates_at_2362 {w j A : ℕ}
    (hLo : 4054 ≤ w) (hHi : w ≤ 4086) (hj : j ≤ 17)
    (hA : A ∈ farTwoFreeMultiplierList) (hQ : 11 ^ j * A ≤ oddPartLimit2362 w)
    (hMod : nonseedValue2362 w (11 ^ j * A) % 3 = 1) :
    11 ^ j * A ∈ candidateOddParts2362 w := by
  have hBound : 11 ^ j * A ≤ 3170173119186403184 :=
    hQ.trans (odd_part_limit_at_2362 hLo hHi).2
  have hMem : 11 ^ j * A ∈ boundedOddPartExpressions :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨A, hA, rfl⟩⟩, decide_eq_true hBound⟩
  rw [bounded_odd_part_expressions_eq] at hMem
  exact List.mem_filter.mpr ⟨hMem, decide_eq_true ⟨hQ, hMod⟩⟩

/-- Odd parts classified by a listed witness or by the surviving pair. -/
def classifiedOddParts2362 (w : ℕ) : List ℕ :=
  (smallDivisorWitnesses2362 w).map Prod.fst ++
    fermatWitnesses2362.filterMap (fun row => if row.1 = w then some row.2.1 else none) ++
    (if w = 4057 then [2618044087] else [])

def nonseedCoverage2362 (w : ℕ) : Bool :=
  (candidateOddParts2362 w).all (classifiedOddParts2362 w).contains

def smallDivisorCheck2362 (w : ℕ) : Bool :=
  (smallDivisorWitnesses2362 w).all fun row =>
    decide (1 < row.2 ∧ row.2 < nonseedValue2362 w row.1 ∧
      nonseedValue2362 w row.1 % row.2 = 0)

theorem nonseed_not_prime_of_small_divisor {w q d : ℕ}
    (hCheck : smallDivisorCheck2362 w = true)
    (hRow : (q, d) ∈ smallDivisorWitnesses2362 w) :
    ¬ (nonseedValue2362 w q).Prime := by
  obtain ⟨hOne, hLess, hRem⟩ := of_decide_eq_true (List.all_eq_true.mp hCheck (q, d) hRow)
  change 1 < d at hOne
  change d < nonseedValue2362 w q at hLess
  intro hPrime
  have hDvd := Nat.dvd_iff_mod_eq_zero.mpr hRem
  exact (hPrime.eq_one_or_self_of_dvd d hDvd).elim (fun hEq => hOne.ne hEq.symm) hLess.ne

def fermatRowGood2362 (row : ℕ × ℕ × ℕ) : Prop :=
  let r := nonseedValue2362 row.1 row.2.1
  0 < row.2.2 ∧ row.2.2 < r ∧ FermatCheck r row.2.2 4148

instance (row : ℕ × ℕ × ℕ) : Decidable (fermatRowGood2362 row) := by
  unfold fermatRowGood2362 FermatCheck
  infer_instance

theorem nonseed_not_prime_of_fermat_row {w q a : ℕ}
    (hCheck : fermatWitnesses2362.all (fun row => decide (fermatRowGood2362 row)) = true)
    (hRow : (w, q, a) ∈ fermatWitnesses2362) : ¬ (nonseedValue2362 w q).Prime := by
  obtain ⟨hPos, hLess, hFermat⟩ : fermatRowGood2362 (w, q, a) :=
    of_decide_eq_true (List.all_eq_true.mp hCheck (w, q, a) hRow)
  exact not_prime_of_fermat_check hPos hLess hFermat

/-- Check classification and all small divisors in a consecutive valuation block. -/
def nonseedCoverageRange2362 (start count : ℕ) : Bool :=
  (List.range' start count).all fun w => nonseedCoverage2362 w && smallDivisorCheck2362 w

theorem nonseed_coverage_range_append {start n m : ℕ}
    (hFirst : nonseedCoverageRange2362 start n = true)
    (hSecond : nonseedCoverageRange2362 (start + n) m = true) :
    nonseedCoverageRange2362 start (n + m) = true := by
  unfold nonseedCoverageRange2362 at *
  rw [← List.range'_append_1, List.all_append, hFirst, hSecond]
  rfl

end OMA.Erdos1052Z11SingleNonseedCandidatesAt2362
