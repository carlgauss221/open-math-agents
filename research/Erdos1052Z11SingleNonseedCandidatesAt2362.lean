import Erdos1052Z11SingleNonseedCandidatesAt2362Fermat1
import Erdos1052Z11SingleNonseedCandidatesAt2362Fermat2
import Erdos1052Z11SingleNonseedCandidatesAt2362Fermat3
import Erdos1052Z11SingleNonseedCandidatesAt2362Fermat4
import Erdos1052Z11SingleNonseedCandidatesAt2362Fermat5
import Erdos1052Z11SingleNonseedCandidatesAt2362Fermat6
import Erdos1052Z11SingleNonseedCandidatesAt2362Fermat7
import Erdos1052Z11SingleNonseedCandidatesAt2362Fermat8
import Erdos1052Z11SingleNonseedCandidatesAt2362Coverage1
import Erdos1052Z11SingleNonseedCandidatesAt2362Coverage2
import Erdos1052Z11SingleNonseedCandidatesAt2362Coverage3

namespace OMA.Erdos1052Z11SingleNonseedCandidatesAt2362

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (oddPartLimit2362 exceptionalLargeNonseed2362)

set_option maxRecDepth 24000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem nonseed_coverage_checked : nonseedCoverageRange2362 4054 33 = true :=
  @nonseed_coverage_range_append 4054 11 22 nonseed_coverage_1_checked
    (@nonseed_coverage_range_append 4065 11 11 nonseed_coverage_2_checked
      nonseed_coverage_3_checked)

private theorem fermat_witnesses_checked :
    fermatWitnesses2362.all (fun row => decide (fermatRowGood2362 row)) = true := by
  simp only [fermatWitnesses2362, List.all_append, fermat_block_1_checked, fermat_block_2_checked, fermat_block_3_checked, fermat_block_4_checked, fermat_block_5_checked, fermat_block_6_checked, fermat_block_7_checked, fermat_block_8_checked, Bool.true_and]

/-- The exact odd-part bound and the compositeness witnesses leave just the
exceptional value for a prime large nonseed. -/
theorem large_nonseed_prime_candidate_at_2362 {w j A r : ℕ}
    (hLo : 4054 ≤ w) (hHi : w ≤ 4086) (hj : j ≤ 17)
    (hA : A ∈ farTwoFreeMultiplierList) (hQ : 11 ^ j * A ≤ oddPartLimit2362 w)
    (hrEq : r = 2 ^ w * (11 ^ j * A) - 1) (hrMod : r % 3 = 1)
    (hrPrime : r.Prime) : r = exceptionalLargeNonseed2362 := by
  let q := 11 ^ j * A
  have hValue : r = nonseedValue2362 w q := hrEq
  have hPrime : (nonseedValue2362 w q).Prime := hValue ▸ hrPrime
  have hMod : nonseedValue2362 w q % 3 = 1 := hValue ▸ hrMod
  have hCandidates : q ∈ candidateOddParts2362 w :=
    odd_part_mem_candidates_at_2362 hLo hHi hj hA hQ hMod
  have hW : w ∈ List.range' 4054 33 := List.mem_range'_1.mpr ⟨hLo, by omega⟩
  obtain ⟨hCoverage, hSmallCheck⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp nonseed_coverage_checked w hW)
  have hClassified : q ∈ classifiedOddParts2362 w :=
    List.contains_iff_mem.mp (List.all_eq_true.mp hCoverage q hCandidates)
  simp only [classifiedOddParts2362, List.mem_append, or_assoc] at hClassified
  rcases hClassified with hSmall | hFermat | hExceptional
  · obtain ⟨⟨oddPart, divisor⟩, hRow, hOddPart⟩ := List.mem_map.mp hSmall
    change oddPart = q at hOddPart
    rw [hOddPart] at hRow
    exact (nonseed_not_prime_of_small_divisor hSmallCheck hRow hPrime).elim
  · obtain ⟨⟨val, oddPart, base⟩, hRow, hWitness⟩ := List.mem_filterMap.mp hFermat
    dsimp only at hWitness
    split at hWitness
    next hVal =>
      have hOddPart := Option.some.inj hWitness
      rw [hVal, hOddPart] at hRow
      exact (nonseed_not_prime_of_fermat_row fermat_witnesses_checked hRow hPrime).elim
    next _ => cases hWitness
  · by_cases hw : w = 4057
    · rw [if_pos hw] at hExceptional
      have hq : q = 2618044087 := List.mem_singleton.mp hExceptional
      calc
        r = nonseedValue2362 w q := hValue
        _ = nonseedValue2362 4057 2618044087 := congrArg₂ nonseedValue2362 hw hq
        _ = exceptionalLargeNonseed2362 := rfl
    · simp only [if_neg hw, List.not_mem_nil] at hExceptional

#print axioms large_nonseed_prime_candidate_at_2362

end OMA.Erdos1052Z11SingleNonseedCandidatesAt2362
