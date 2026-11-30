import Erdos1052Z11NearExactTenSixthArithmetic
import Erdos1052Z11NearExactTenSixthTraversalData
import Erdos1052Z11NearExactTenPrefixCuts

namespace OMA.Erdos1052Z11NearExactTenSixthThresholds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearEightCandidates
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors excludedFactor)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFourthThresholds (criticalLower)
open OMA.Erdos1052Z11NearFifthThresholds (doubleCritical)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

set_option maxRecDepth 27000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private def rawList (b c : ℕ) (hasParent : ℕ → Prop) [DecidablePred hasParent] : List ℕ :=
  nearEightCoreList b c 4 ++
    ((nearEightSourceList b c 4).filter fun pair => decide (hasParent pair.1)).map Prod.snd

private theorem raw_list_mem {b c x : ℕ} {hasParent : ℕ → Prop} [DecidablePred hasParent]
    (hx : x ∈ nearEightCoreCandidates b c 4 ∪
      ((nearEightSourcePairs b c 4).filter fun pair => hasParent pair.1).image Prod.snd) :
    x ∈ rawList b c hasParent := by
  unfold rawList
  apply List.mem_append.mpr
  rcases Finset.mem_union.mp hx with hCore | hSource
  · exact Or.inl (List.mem_toFinset.mp hCore)
  · obtain ⟨pair,hPair,hEq⟩ := Finset.mem_image.mp hSource
    obtain ⟨hListed,hParent⟩ := Finset.mem_filter.mp hPair
    exact Or.inr <| List.mem_map.mpr
      ⟨pair, List.mem_filter.mpr ⟨List.mem_toFinset.mp hListed, decide_eq_true hParent⟩, hEq⟩

private def thirdGuard (b c p q floor r : ℕ) : Prop :=
  let used := (insert p (availableFactors b c)).filter fun d => d ∣ p + 1 ∨ d ∣ q + 1
  (q < r ∧ floor < r ∧ r < 256 * floor + 1 ∧ ¬ excludedFactor c ∣ r + 1 ∧
    ∀ d ∈ used, ¬ d ∣ r + 1) ∧ r < 8 * (floor + 2) + 1

private instance (b c p q floor r : ℕ) : Decidable (thirdGuard b c p q floor r) := by
  unfold thirdGuard
  infer_instance

private def fourthGuard (b c p q r floor s : ℕ) : Prop :=
  let used := (insert q (insert p (availableFactors b c))).filter fun d =>
    d ∣ p + 1 ∨ d ∣ q + 1 ∨ d ∣ r + 1
  (r < s ∧ floor < s ∧ s < 72 * floor + 1 ∧ ¬ excludedFactor c ∣ s + 1 ∧
    ∀ d ∈ used, ¬ d ∣ s + 1) ∧ s < 7 * (floor + 2) + 1

private instance (b c p q r floor s : ℕ) : Decidable (fourthGuard b c p q r floor s) := by
  unfold fourthGuard
  infer_instance

private theorem third_mem_data {b c p q r : ℕ} (hr : r ∈ nearThirdCandidates b c p q)
    (hCut : r < remainingCountCutoff 8 (nearPrefixProducts b c [p,q])) :
    r ∈ rawList b c (fun d => d = p ∨ d = q) ∧
      thirdGuard b c p q (lowerThreshold (nearPrefixProducts b c [p,q])) r := by
  unfold nearThirdCandidates at hr
  obtain ⟨hRaw,hGuard⟩ := Finset.mem_filter.mp hr
  exact ⟨raw_list_mem hRaw,hGuard,hCut⟩

private theorem fourth_mem_data {b c p q r s : ℕ} (hs : s ∈ nearFourthCandidates b c p q r)
    (hCut : s < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r])) :
    s ∈ rawList b c (fun d => d = p ∨ d = q ∨ d = r) ∧
      fourthGuard b c p q r (lowerThreshold (nearPrefixProducts b c [p,q,r])) s := by
  unfold nearFourthCandidates at hs
  obtain ⟨hRaw,hGuard⟩ := Finset.mem_filter.mp hs
  exact ⟨raw_list_mem hRaw,hGuard,hCut⟩

private def annotationChecked (b c : ℕ) (row : FifthCutoffRow) : Prop :=
  let V := nearPrefixProducts b c [row.p,row.q,row.r,row.s]
  lowerThreshold V = row.floor ∧ criticalLower V sixthMaximum = row.critical

private instance (b c : ℕ) (row : FifthCutoffRow) : Decidable (annotationChecked b c row) := by
  unfold annotationChecked
  infer_instance

private def thirdRowChecked (b c p q : ℕ) (row : ThirdTraversalRow) : Prop :=
  let T := nearPrefixProducts b c [p,q,row.r]
  let slice := exceptionSlice b c row
  lowerThreshold T = row.floor ∧ doubleCritical T sixthMaximum = row.critical ∧
    (rawList b c (fun d => d = p ∨ d = q ∨ d = row.r)).all (fun s =>
      decide ((s ≤ row.critical ∧ fourthGuard b c p q row.r row.floor s) →
        slice.any (fun entry => decide (entry.p = p ∧ entry.q = q ∧ entry.r = row.r ∧ entry.s = s)) = true)) =
      true ∧ slice.all (fun e => decide (annotationChecked b c e)) = true

private instance (b c p q : ℕ) (row : ThirdTraversalRow) : Decidable (thirdRowChecked b c p q row) := by
  unfold thirdRowChecked
  infer_instance

private def pairRowChecked (b c : ℕ) (row : PairTraversalRow) : Prop :=
  let S := nearPrefixProducts b c [row.p,row.q]
  lowerThreshold S = row.floor ∧ tripleCritical S sixthMaximum = row.critical ∧
    (rawList b c (fun d => d = row.p ∨ d = row.q)).all (fun r =>
      decide ((r ≤ row.critical ∧ thirdGuard b c row.p row.q row.floor r) →
        row.thirdRows.any (fun tr => decide (tr.r = r)) = true)) = true ∧
    row.thirdRows.all (fun tr => decide (thirdRowChecked b c row.p row.q tr)) = true

private instance (b c : ℕ) (row : PairTraversalRow) : Decidable (pairRowChecked b c row) := by
  unfold pairRowChecked
  infer_instance

private theorem checked_first_near (i : Fin (pairTraversalRows 57541523965341613 25364273089539473407).length) :
    pairRowChecked 57541523965341613 25364273089539473407 ((pairTraversalRows 57541523965341613 25364273089539473407).get i) := by
  fin_cases i <;> decide +kernel

private theorem checked_first_farther (i : Fin (pairTraversalRows 57541523965341613 40509232342592651263).length) :
    pairRowChecked 57541523965341613 40509232342592651263 ((pairTraversalRows 57541523965341613 40509232342592651263).get i) := by
  fin_cases i <;> decide +kernel

private theorem checked_second_near (i : Fin (pairTraversalRows 57541523968855453 25364273089539473407).length) :
    pairRowChecked 57541523968855453 25364273089539473407 ((pairTraversalRows 57541523968855453 25364273089539473407).get i) := by
  fin_cases i <;> decide +kernel

private theorem checked_second_farther (i : Fin (pairTraversalRows 57541523968855453 40509232342592651263).length) :
    pairRowChecked 57541523968855453 40509232342592651263 ((pairTraversalRows 57541523968855453 40509232342592651263).get i) := by
  fin_cases i <;> decide +kernel

private theorem checked_row {b c : ℕ} {row : PairTraversalRow} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hRow : row ∈ pairTraversalRows b c) : pairRowChecked b c row := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hRow
  rw [← hi]
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact checked_first_near i
  · exact checked_first_farther i
  · exact checked_second_near i
  · exact checked_second_farther i

/-- When neither earlier comparison is enough, a checked exception records the final window. -/
theorem sixth_exception_of_prefix {b c p q r s : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hPair : (p,q) ∈ exceptionalPairList b c)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (hrCut : r < remainingCountCutoff 8 (nearPrefixProducts b c [p,q]))
    (hsCut : s < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r]))
    (hrSmall : r ≤ tripleCritical (nearPrefixProducts b c [p,q]) sixthMaximum)
    (hsSmall : s ≤ doubleCritical (nearPrefixProducts b c [p,q,r]) sixthMaximum) :
    ∃ e ∈ exceptionPrefixes b c, e.p = p ∧ e.q = q ∧ e.r = r ∧ e.s = s ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s]) = e.floor ∧
      criticalLower (nearPrefixProducts b c [p,q,r,s]) sixthMaximum = e.critical := by
  obtain ⟨pair,hPairRow,hPQ⟩ := List.mem_map.mp hPair
  have ⟨hP,hQ⟩ : pair.p = p ∧ pair.q = q := Prod.mk.inj hPQ
  obtain ⟨hFloor,hTriple,hComplete,hFourth⟩ := checked_row hb hc hPairRow
  simp only [hP,hQ] at hFloor hTriple hComplete hFourth
  obtain ⟨hRList,hRGuard⟩ := third_mem_data hr hrCut
  rw [hFloor] at hRGuard
  have hRBelow : r ≤ pair.critical := hTriple ▸ hrSmall
  have hCompleteImp := of_decide_eq_true (List.all_eq_true.mp hComplete r hRList)
  obtain ⟨third,hThird,hValue⟩ := List.any_eq_true.mp (hCompleteImp ⟨hRBelow,hRGuard⟩)
  have hR : third.r = r := of_decide_eq_true hValue
  have hChecked := of_decide_eq_true (List.all_eq_true.mp hFourth third hThird)
  obtain ⟨hThirdFloor,hThirdCrit,hCompleteS,hAnnotated⟩ := hChecked
  simp only [hR] at hThirdFloor hThirdCrit hCompleteS
  obtain ⟨hSList,hSGuard⟩ := fourth_mem_data hs hsCut
  rw [hThirdFloor] at hSGuard
  have hSBelow : s ≤ third.critical := hThirdCrit ▸ hsSmall
  have hCompleteSImp := of_decide_eq_true (List.all_eq_true.mp hCompleteS s hSList)
  obtain ⟨entry,hEntry,hFields⟩ := List.any_eq_true.mp (hCompleteSImp ⟨hSBelow,hSGuard⟩)
  have ⟨hEp,hEq,hEr,hEs⟩ : entry.p = p ∧ entry.q = q ∧ entry.r = r ∧ entry.s = s :=
    of_decide_eq_true hFields
  have hProof := of_decide_eq_true (List.all_eq_true.mp hAnnotated entry hEntry)
  obtain ⟨hEFloor,hECrit⟩ := hProof
  simp only [hEp,hEq,hEr,hEs] at hEFloor hECrit
  exact ⟨entry,List.mem_of_mem_drop (List.mem_of_mem_take hEntry),
    hEp,hEq,hEr,hEs,hEFloor,hECrit⟩

end OMA.Erdos1052Z11NearExactTenSixthThresholds
