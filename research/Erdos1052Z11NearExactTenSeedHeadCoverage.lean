import Erdos1052Z11NearExactTenSeedTraversalSupport

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

open OMA.Erdos1052Z11NearEightCandidates
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates nearMinimumCandidateList)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors excludedFactor)
open OMA.Erdos1052Z11NearSecondData (closeSecondLimit)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

set_option maxRecDepth 36000
set_option maxHeartbeats 0

private def firstAdmitted (b c p : ℕ) : Prop :=
  p < remainingCountCutoff 9 (nearPrefixProducts b c []) ∧
  p < seedCutAt 7 (lowerThreshold (nearPrefixProducts b c []))

instance (b c p : ℕ) : Decidable (firstAdmitted b c p) := by
  unfold firstAdmitted
  infer_instance

private def secondAdmitted (b c p q : ℕ) : Prop :=
  let T := lowerThreshold (nearPrefixProducts b c [p])
  let used := (availableFactors b c).filter fun d => d ∣ p + 1
  q < seedCutAt 6 T ∧ q < 8 * (T + 2) + 1 ∧
  p < q ∧ T < q ∧ q < closeSecondLimit b c p ∧ ¬ excludedFactor c ∣ q + 1 ∧
  ∀ d ∈ used, ¬ d ∣ q + 1

instance (b c p q : ℕ) : Decidable (secondAdmitted b c p q) := by
  unfold secondAdmitted
  infer_instance

private def secondRaw (b c p : ℕ) : List ℕ :=
  nearEightCoreList b c 3 ++
    ((nearEightSourceList b c 3).filter fun pair => decide (pair.1 = p)).map Prod.snd

private theorem second_mem_raw {b c p q : ℕ} (hq : q ∈ nearSecondCandidates b c p) :
    q ∈ secondRaw b c p := by
  unfold nearSecondCandidates at hq
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hq).1 with hCore | hSource
  · exact List.mem_append_left _ (List.mem_toFinset.mp hCore)
  · obtain ⟨pair,hPair,hEq⟩ := Finset.mem_image.mp hSource
    obtain ⟨hListed,hParent⟩ := Finset.mem_filter.mp hPair
    exact List.mem_append_right _ <| List.mem_map.mpr
      ⟨pair,List.mem_filter.mpr ⟨List.mem_toFinset.mp hListed,decide_eq_true hParent⟩,hEq⟩

/-- The next permitted prime in each qualifying first-prime row is listed. -/
def secondRowsCheck (b c p : ℕ) : Bool :=
  if firstAdmitted b c p then
    (secondRaw b c p).all fun q =>
      if secondAdmitted b c p q then
        (seedPairRows b c).any fun row => decide (row.p = p ∧ row.q = q)
      else true
  else true

/-- The annotated threshold and the third choices in a pair row. -/
def thirdRowsCheck (b c : ℕ) (row : SeedPairRow) : Bool :=
  decide (lowerThreshold (nearPrefixProducts b c [row.p,row.q]) = row.floor) &&
    (rawList b c (fun d => d = row.p ∨ d = row.q)).all fun r =>
      if thirdGuard b c row.p row.q row.floor r then
        row.thirds.any fun third => decide (third.value = r)
      else true

/-- Correct first- and second-prefix checks cover every qualifying first-three-prime tuple. -/
theorem seed_head_of_checks {b c p q r : ℕ}
    (hSecond : secondRowsCheck b c p = true)
    (hThird : ∀ row ∈ seedPairRows b c, thirdRowsCheck b c row = true)
    (hq : q ∈ nearSecondCandidates b c p) (hr : r ∈ nearThirdCandidates b c p q)
    (hpCut : p < remainingCountCutoff 9 (nearPrefixProducts b c []))
    (hqCut : q < remainingCountCutoff 8 (nearPrefixProducts b c [p]))
    (hrCut : r < remainingCountCutoff 7 (nearPrefixProducts b c [p,q]))
    (hpSeed : p < seedCutAt 7 (lowerThreshold (nearPrefixProducts b c [])))
    (hqSeed : q < seedCutAt 6 (lowerThreshold (nearPrefixProducts b c [p])))
    (hrSeed : r < seedCutAt 5 (lowerThreshold (nearPrefixProducts b c [p,q]))) :
    ∃ row ∈ seedHeadRows b c, row.p = p ∧ row.q = q ∧ row.r = r := by
  have hpAdmitted : firstAdmitted b c p := ⟨hpCut,hpSeed⟩
  have hqAdmitted : secondAdmitted b c p q := by
    unfold nearSecondCandidates at hq
    exact ⟨hqSeed,hqCut,(Finset.mem_filter.mp hq).2⟩
  unfold secondRowsCheck at hSecond
  rw [if_pos hpAdmitted] at hSecond
  have hAny := List.all_eq_true.mp hSecond q (second_mem_raw hq)
  rw [if_pos hqAdmitted] at hAny
  obtain ⟨pair,hPair,hFields⟩ := List.any_eq_true.mp hAny
  obtain ⟨hP,hQ⟩ := of_decide_eq_true hFields
  have hPairCheck := hThird pair hPair
  unfold thirdRowsCheck at hPairCheck
  simp only [hP,hQ,Bool.and_eq_true] at hPairCheck
  have hFloor := of_decide_eq_true hPairCheck.1
  obtain ⟨hRList,hRGuard⟩ := third_mem_data hr hrCut hrSeed
  rw [hFloor] at hRGuard
  have hAnyR := List.all_eq_true.mp hPairCheck.2 r hRList
  rw [if_pos hRGuard] at hAnyR
  obtain ⟨third,hThirdMem,hR⟩ := List.any_eq_true.mp hAnyR
  refine ⟨⟨pair.p,pair.q,third.value,third.floor⟩,?_,hP,hQ,of_decide_eq_true hR⟩
  unfold seedHeadRows
  exact List.mem_flatMap.mpr ⟨pair,hPair,List.mem_map.mpr ⟨third,hThirdMem,rfl⟩⟩

#print axioms seed_head_of_checks

end OMA.Erdos1052Z11NearExactTenSeedTraversal
