import Erdos1052Z11SingleNonseedCandidatesAt2458Fermat1
import Erdos1052Z11SingleNonseedCandidatesAt2458Fermat2
import Erdos1052Z11SingleNonseedCandidatesAt2458Fermat3
import Erdos1052Z11SingleNonseedCandidatesAt2458Fermat4
import Erdos1052Z11SingleNonseedCandidatesAt2458Fermat5
import Erdos1052Z11SingleNonseedCandidatesAt2458Fermat6
import Erdos1052Z11SingleNonseedCandidatesAt2458Fermat7
import Erdos1052Z11SingleNonseedCandidatesAt2458Fermat8
import Erdos1052Z11SingleNonseedCandidatesAt2458Fermat9
import Erdos1052Z11SingleNonseedCandidatesAt2458Fermat10
import Erdos1052Z11SingleNonseedCandidatesAt2458Fermat11
import Erdos1052Z11SingleNonseedCandidatesAt2458Fermat12
import Erdos1052Z11SingleNonseedCandidatesAt2458Fermat13
import Erdos1052Z11SingleNonseedCandidatesAt2458Fermat14
import Erdos1052Z11SingleNonseedCandidatesAt2458Coverage1
import Erdos1052Z11SingleNonseedCandidatesAt2458Coverage2
import Erdos1052Z11SingleNonseedCandidatesAt2458Coverage3

namespace OMA.Erdos1052Z11SingleNonseedCandidatesAt2458

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (oddPartLimit2458)

set_option maxRecDepth 24000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem nonseed_coverage_checked : nonseedCoverageRange2458 4217 34 = true :=
  @nonseed_coverage_range_append 4217 11 23 nonseed_coverage_1_checked
    (@nonseed_coverage_range_append 4228 11 12 nonseed_coverage_2_checked
      nonseed_coverage_3_checked)

private theorem fermat_witnesses_checked :
    fermatWitnesses2458.all (fun row => decide (fermatRowGood2458 row)) = true := by
  simp only [fermatWitnesses2458, List.all_append, fermat_block_1_checked, fermat_block_2_checked, fermat_block_3_checked, fermat_block_4_checked, fermat_block_5_checked, fermat_block_6_checked, fermat_block_7_checked, fermat_block_8_checked,
    fermat_block_9_checked, fermat_block_10_checked, fermat_block_11_checked,
    fermat_block_12_checked, fermat_block_13_checked, fermat_block_14_checked, Bool.true_and]

/-- The exact odd-part bound and compositeness witnesses rule out a prime
large nonseed in the specified valuation window. -/
theorem no_large_nonseed_prime_candidate_at_2458 {w j A r : ℕ}
    (hLo : 4217 ≤ w) (hHi : w ≤ 4250) (hj : j ≤ 18)
    (hA : A ∈ farTwoFreeMultiplierList) (hQ : 11 ^ j * A ≤ oddPartLimit2458 w)
    (hrEq : r = 2 ^ w * (11 ^ j * A) - 1) (hrMod : r % 3 = 1)
    (hrPrime : r.Prime) : False := by
  let q := 11 ^ j * A
  have hValue : r = nonseedValue2458 w q := hrEq
  have hPrime : (nonseedValue2458 w q).Prime := hValue ▸ hrPrime
  have hMod : nonseedValue2458 w q % 3 = 1 := hValue ▸ hrMod
  have hCandidates : q ∈ candidateOddParts2458 w :=
    odd_part_mem_candidates_at_2458 hLo hHi hj hA hQ hMod
  have hW : w ∈ List.range' 4217 34 := List.mem_range'_1.mpr ⟨hLo, by omega⟩
  obtain ⟨hCoverage, hSmallCheck⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp nonseed_coverage_checked w hW)
  have hClassified : q ∈ classifiedOddParts2458 w :=
    List.contains_iff_mem.mp (List.all_eq_true.mp hCoverage q hCandidates)
  simp only [classifiedOddParts2458, List.mem_append] at hClassified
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

#print axioms no_large_nonseed_prime_candidate_at_2458

end OMA.Erdos1052Z11SingleNonseedCandidatesAt2458
