import Erdos1052Z11NearExactTenSeventhArithmetic
import Erdos1052Z11NearExactTenSeventhTraversalData
import Erdos1052Z11NearExactTenPrefixCuts

namespace OMA.Erdos1052Z11NearExactTenSeventhThresholds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates nearMinimumCandidateList)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

set_option maxRecDepth 26000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private def pairChecked (b c p q : ℕ) : Prop :=
  let S := nearPrefixProducts b c [p,q]
  q < remainingCountCutoff 8 (nearPrefixProducts b c [p]) →
    (seventhMaximum + 2) * S.1 < 2 * (seventhMaximum + 1) * S.2 ∧
      (scaledCritical S seventhMaximum 4 ≤ max q (lowerThreshold S) ∨ (p,q) ∈ exceptionalPairList b c)

private instance (b c p q : ℕ) : Decidable (pairChecked b c p q) := by
  unfold pairChecked
  infer_instance

private theorem checked_first_near (i : Fin (nearMinimumCandidateList 57541523965341613 25364273089539473407).length) :
    let p := (nearMinimumCandidateList 57541523965341613 25364273089539473407).get i
    p < remainingCountCutoff 9 (nearPrefixProducts 57541523965341613 25364273089539473407 []) →
      ∀ q ∈ nearSecondCandidates 57541523965341613 25364273089539473407 p, pairChecked 57541523965341613 25364273089539473407 p q := by
  fin_cases i <;> decide +kernel

private theorem checked_first_farther (i : Fin (nearMinimumCandidateList 57541523965341613 40509232342592651263).length) :
    let p := (nearMinimumCandidateList 57541523965341613 40509232342592651263).get i
    p < remainingCountCutoff 9 (nearPrefixProducts 57541523965341613 40509232342592651263 []) →
      ∀ q ∈ nearSecondCandidates 57541523965341613 40509232342592651263 p, pairChecked 57541523965341613 40509232342592651263 p q := by
  fin_cases i <;> decide +kernel

private theorem checked_second_near (i : Fin (nearMinimumCandidateList 57541523968855453 25364273089539473407).length) :
    let p := (nearMinimumCandidateList 57541523968855453 25364273089539473407).get i
    p < remainingCountCutoff 9 (nearPrefixProducts 57541523968855453 25364273089539473407 []) →
      ∀ q ∈ nearSecondCandidates 57541523968855453 25364273089539473407 p, pairChecked 57541523968855453 25364273089539473407 p q := by
  fin_cases i <;> decide +kernel

private theorem checked_second_farther (i : Fin (nearMinimumCandidateList 57541523968855453 40509232342592651263).length) :
    let p := (nearMinimumCandidateList 57541523968855453 40509232342592651263).get i
    p < remainingCountCutoff 9 (nearPrefixProducts 57541523968855453 40509232342592651263 []) →
      ∀ q ∈ nearSecondCandidates 57541523968855453 40509232342592651263 p, pairChecked 57541523968855453 40509232342592651263 p q := by
  fin_cases i <;> decide +kernel

/-- The first two choices either settle the critical bound directly or enter the pair table. -/
theorem seventh_pair_checks {b c p q : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hpCut : p < remainingCountCutoff 9 (nearPrefixProducts b c []))
    (hqCut : q < remainingCountCutoff 8 (nearPrefixProducts b c [p])) :
    let S := nearPrefixProducts b c [p,q]
    (seventhMaximum + 2) * S.1 < 2 * (seventhMaximum + 1) * S.2 ∧
      (scaledCritical S seventhMaximum 4 ≤ max q (lowerThreshold S) ∨ (p,q) ∈ exceptionalPairList b c) := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hp)
  rw [← hi] at hq hpCut hqCut ⊢
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact checked_first_near i hpCut q hq hqCut
  · exact checked_first_farther i hpCut q hq hqCut
  · exact checked_second_near i hpCut q hq hqCut
  · exact checked_second_farther i hpCut q hq hqCut

end OMA.Erdos1052Z11NearExactTenSeventhThresholds
