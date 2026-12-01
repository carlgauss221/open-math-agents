import Erdos1052Z11SingleNonseedCandidatesAt2558Fermat1
import Erdos1052Z11SingleNonseedCandidatesAt2558Fermat2
import Erdos1052Z11SingleNonseedCandidatesAt2558Fermat3
import Erdos1052Z11SingleNonseedCandidatesAt2558Fermat4
import Erdos1052Z11SingleNonseedCandidatesAt2558Fermat5
import Erdos1052Z11SingleNonseedCandidatesAt2558Fermat6
import Erdos1052Z11SingleNonseedCandidatesAt2558Fermat7
import Erdos1052Z11SingleNonseedCandidatesAt2558Fermat8
import Erdos1052Z11SingleNonseedCandidatesAt2558Fermat9
import Erdos1052Z11SingleNonseedCandidatesAt2558Fermat10
import Erdos1052Z11SingleNonseedCandidatesAt2558Fermat11
import Erdos1052Z11SingleNonseedCandidatesAt2558Fermat12
import Erdos1052Z11SingleNonseedCandidatesAt2558Coverage1
import Erdos1052Z11SingleNonseedCandidatesAt2558Coverage2
import Erdos1052Z11SingleNonseedCandidatesAt2558Coverage3

namespace OMA.Erdos1052Z11SingleNonseedCandidatesAt2558

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (oddPartLimit2558)

set_option maxRecDepth 24000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem nonseed_coverage_checked : nonseedCoverageRange2558 4390 35 = true :=
  @nonseed_coverage_range_append 4390 12 23 nonseed_coverage_1_checked
    (@nonseed_coverage_range_append 4402 12 11 nonseed_coverage_2_checked
      nonseed_coverage_3_checked)

private theorem fermat_witnesses_checked :
    fermatWitnesses2558.all (fun row => decide (fermatRowGood2558 row)) = true := by
  simp only [fermatWitnesses2558, List.all_append, fermat_block_1_checked, fermat_block_2_checked, fermat_block_3_checked, fermat_block_4_checked, fermat_block_5_checked, fermat_block_6_checked, fermat_block_7_checked, fermat_block_8_checked,
    fermat_block_9_checked, fermat_block_10_checked, fermat_block_11_checked, fermat_block_12_checked, Bool.true_and]

/-- All candidates in the odd-part window are composite. -/
theorem no_large_nonseed_prime_candidate_at_2558 {w j A r : ℕ}
    (hLo : 4390 ≤ w) (hHi : w ≤ 4424) (hj : j ≤ 18)
    (hA : A ∈ farTwoFreeMultiplierList) (hQ : 11 ^ j * A ≤ oddPartLimit2558 w)
    (hrEq : r = 2 ^ w * (11 ^ j * A) - 1) (hrMod : r % 3 = 1)
    (hrPrime : r.Prime) : False := by
  let q := 11 ^ j * A
  have hValue : r = nonseedValue2558 w q := hrEq
  have hPrime : (nonseedValue2558 w q).Prime := hValue ▸ hrPrime
  have hMod : nonseedValue2558 w q % 3 = 1 := hValue ▸ hrMod
  have hCandidates : q ∈ candidateOddParts2558 w :=
    odd_part_mem_candidates_at_2558 hLo hHi hj hA hQ hMod
  have hW : w ∈ List.range' 4390 35 := List.mem_range'_1.mpr ⟨hLo, by omega⟩
  obtain ⟨hCoverage, hSmallCheck⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp nonseed_coverage_checked w hW)
  have hClassified : q ∈ classifiedOddParts2558 w :=
    List.contains_iff_mem.mp (List.all_eq_true.mp hCoverage q hCandidates)
  simp only [classifiedOddParts2558, List.mem_append] at hClassified
  rcases hClassified with hSmall | hFermat
  · obtain ⟨⟨oddPart, divisor⟩, hRow, hOddPart⟩ := List.mem_map.mp hSmall
    change oddPart = q at hOddPart
    rw [hOddPart] at hRow
    exact nonseed_not_prime_of_small_divisor hSmallCheck hRow hPrime
  · obtain ⟨⟨val, oddPart, base⟩, hRow, hWitness⟩ := List.mem_filterMap.mp hFermat
    dsimp only at hWitness
    split at hWitness
    next hVal =>
      have hOddPart := Option.some.inj hWitness
      rw [hVal, hOddPart] at hRow
      exact nonseed_not_prime_of_fermat_row fermat_witnesses_checked hRow hPrime
    next _ => cases hWitness

#print axioms no_large_nonseed_prime_candidate_at_2558

end OMA.Erdos1052Z11SingleNonseedCandidatesAt2558
