import Erdos1052Z11SingleNonseedCandidatesAt2446Fermat1
import Erdos1052Z11SingleNonseedCandidatesAt2446Fermat2
import Erdos1052Z11SingleNonseedCandidatesAt2446Fermat3
import Erdos1052Z11SingleNonseedCandidatesAt2446Fermat4
import Erdos1052Z11SingleNonseedCandidatesAt2446Fermat5
import Erdos1052Z11SingleNonseedCandidatesAt2446Fermat6
import Erdos1052Z11SingleNonseedCandidatesAt2446Fermat7
import Erdos1052Z11SingleNonseedCandidatesAt2446Fermat8
import Erdos1052Z11SingleNonseedCandidatesAt2446Fermat9
import Erdos1052Z11SingleNonseedCandidatesAt2446Fermat10
import Erdos1052Z11SingleNonseedCandidatesAt2446Fermat11
import Erdos1052Z11SingleNonseedCandidatesAt2446Coverage1
import Erdos1052Z11SingleNonseedCandidatesAt2446Coverage2
import Erdos1052Z11SingleNonseedCandidatesAt2446Coverage3

namespace OMA.Erdos1052Z11SingleNonseedCandidatesAt2446

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11OddPartBoundsAt2446 (oddPartLimit2446 exceptionalLargeNonseed2446)

set_option maxRecDepth 24000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

private theorem nonseed_coverage_checked : nonseedCoverageRange2446 4196 33 = true :=
  @nonseed_coverage_range_append 4196 11 22 nonseed_coverage_1_checked
    (@nonseed_coverage_range_append 4207 11 11 nonseed_coverage_2_checked
      nonseed_coverage_3_checked)

private theorem fermat_witnesses_checked :
    fermatWitnesses2446.all (fun row => decide (fermatRowGood2446 row)) = true := by
  simp only [fermatWitnesses2446, List.all_append, fermat_block_1_checked, fermat_block_2_checked, fermat_block_3_checked, fermat_block_4_checked, fermat_block_5_checked, fermat_block_6_checked, fermat_block_7_checked, fermat_block_8_checked,
    fermat_block_9_checked, fermat_block_10_checked, fermat_block_11_checked, Bool.true_and]

/-- The exact odd-part bound and the compositeness witnesses leave just the
exceptional value for a prime large nonseed. -/
theorem large_nonseed_prime_candidate_at_2446 {w j A r : ℕ}
    (hLo : 4196 ≤ w) (hHi : w ≤ 4228) (hj : j ≤ 18)
    (hA : A ∈ farTwoFreeMultiplierList) (hQ : 11 ^ j * A ≤ oddPartLimit2446 w)
    (hrEq : r = 2 ^ w * (11 ^ j * A) - 1) (hrMod : r % 3 = 1)
    (hrPrime : r.Prime) : r = exceptionalLargeNonseed2446 := by
  let q := 11 ^ j * A
  have hValue : r = nonseedValue2446 w q := hrEq
  have hPrime : (nonseedValue2446 w q).Prime := hValue ▸ hrPrime
  have hMod : nonseedValue2446 w q % 3 = 1 := hValue ▸ hrMod
  have hCandidates : q ∈ candidateOddParts2446 w :=
    odd_part_mem_candidates_at_2446 hLo hHi hj hA hQ hMod
  have hW : w ∈ List.range' 4196 33 := List.mem_range'_1.mpr ⟨hLo, by omega⟩
  obtain ⟨hCoverage, hSmallCheck⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp nonseed_coverage_checked w hW)
  have hClassified : q ∈ classifiedOddParts2446 w :=
    List.contains_iff_mem.mp (List.all_eq_true.mp hCoverage q hCandidates)
  simp only [classifiedOddParts2446, List.mem_append, or_assoc] at hClassified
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
  · by_cases hw : w = 4198
    · rw [if_pos hw] at hExceptional
      have hq : q = 1331 := List.mem_singleton.mp hExceptional
      calc
        r = nonseedValue2446 w q := hValue
        _ = nonseedValue2446 4198 1331 := congrArg₂ nonseedValue2446 hw hq
        _ = exceptionalLargeNonseed2446 := rfl
    · simp only [if_neg hw, List.not_mem_nil] at hExceptional

#print axioms large_nonseed_prime_candidate_at_2446

end OMA.Erdos1052Z11SingleNonseedCandidatesAt2446
