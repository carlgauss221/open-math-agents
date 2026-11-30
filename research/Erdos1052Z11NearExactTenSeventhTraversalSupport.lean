import Erdos1052Z11NearExactTenSeventhArithmetic
import Erdos1052Z11NearExactTenSeventhTraversalData
import Erdos1052Z11NearExactTenSeventhFifthWindow
import Erdos1052Z11NearExactTenPrefixCuts

namespace OMA.Erdos1052Z11NearExactTenSeventhThresholds

open OMA.Erdos1052Z11NearEightCandidates
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors excludedFactor)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearFourthThresholds (criticalLower)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

set_option maxRecDepth 27000
set_option maxHeartbeats 0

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
    ∀ d ∈ used, ¬ d ∣ r + 1) ∧ r < 7 * (floor + 2) + 1

private instance (b c p q floor r : ℕ) : Decidable (thirdGuard b c p q floor r) := by
  unfold thirdGuard
  infer_instance

private def fourthGuard (b c p q r floor s : ℕ) : Prop :=
  let used := (insert q (insert p (availableFactors b c))).filter fun d =>
    d ∣ p + 1 ∨ d ∣ q + 1 ∨ d ∣ r + 1
  (r < s ∧ floor < s ∧ s < 72 * floor + 1 ∧ ¬ excludedFactor c ∣ s + 1 ∧
    ∀ d ∈ used, ¬ d ∣ s + 1) ∧ s < 6 * (floor + 2) + 1

private instance (b c p q r floor s : ℕ) : Decidable (fourthGuard b c p q r floor s) := by
  unfold fourthGuard
  infer_instance

private def fifthGuard (b c p q r s floor t : ℕ) : Prop :=
  let U : Finset ℕ := {p,q,r,s}
  let used := (insert r (insert q (insert p (availableFactors b c)))).filter fun d =>
    ∃ y ∈ U, d ∣ y + 1
  (s < t ∧ floor < t ∧ t < 80 * floor + 1 ∧ ¬ excludedFactor c ∣ t + 1 ∧
    ∀ d ∈ used, ¬ d ∣ t + 1) ∧ t < 5 * (floor + 2) + 1

private instance (b c p q r s floor t : ℕ) : Decidable (fifthGuard b c p q r s floor t) := by
  unfold fifthGuard
  infer_instance

private theorem third_mem_data {b c p q r : ℕ} (hr : r ∈ nearThirdCandidates b c p q)
    (hCut : r < remainingCountCutoff 7 (nearPrefixProducts b c [p,q])) :
    r ∈ rawList b c (fun d => d = p ∨ d = q) ∧
      thirdGuard b c p q (lowerThreshold (nearPrefixProducts b c [p,q])) r := by
  unfold nearThirdCandidates at hr
  obtain ⟨hRaw,hGuard⟩ := Finset.mem_filter.mp hr
  exact ⟨raw_list_mem hRaw,hGuard,hCut⟩

private theorem fourth_mem_data {b c p q r s : ℕ} (hs : s ∈ nearFourthCandidates b c p q r)
    (hCut : s < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r])) :
    s ∈ rawList b c (fun d => d = p ∨ d = q ∨ d = r) ∧
      fourthGuard b c p q r (lowerThreshold (nearPrefixProducts b c [p,q,r])) s := by
  unfold nearFourthCandidates at hs
  obtain ⟨hRaw,hGuard⟩ := Finset.mem_filter.mp hs
  exact ⟨raw_list_mem hRaw,hGuard,hCut⟩

private theorem fifth_mem_data {b c p q r s t : ℕ} (ht : t ∈ nearFifthCandidates b c p q r s)
    (hCut : t < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s])) :
    fifthGuard b c p q r s (lowerThreshold (nearPrefixProducts b c [p,q,r,s])) t := by
  unfold nearFifthCandidates at ht
  exact ⟨(Finset.mem_filter.mp ht).2,hCut⟩

private def annotationChecked (b c : ℕ) (row : SeventhCutoffRow) : Prop :=
  let V := nearPrefixProducts b c [row.p,row.q,row.r,row.s,row.t]
  lowerThreshold V = row.floor ∧ criticalLower V seventhMaximum = row.critical

private instance (b c : ℕ) (row : SeventhCutoffRow) : Decidable (annotationChecked b c row) := by
  unfold annotationChecked
  infer_instance

private def fourthRowChecked (b c p q r : ℕ) (row : FourthTraversalRow) : Prop :=
  let V := nearPrefixProducts b c [p,q,r,row.s]
  let slice := exceptionSlice b c p q row
  lowerThreshold V = row.floor ∧ scaledCritical V seventhMaximum 2 = row.critical ∧
    (fifthCandidatesInWindow b c p q r row.s (max row.s row.floor) row.critical).all (fun t =>
      decide (fifthGuard b c p q r row.s row.floor t →
        slice.any (fun e => decide
          (e.p = p ∧ e.q = q ∧ e.r = r ∧ e.s = row.s ∧ e.t = t)) = true)) = true ∧
    slice.all (fun e => decide (annotationChecked b c e)) = true

private instance (b c p q r : ℕ) (row : FourthTraversalRow) : Decidable (fourthRowChecked b c p q r row) := by
  unfold fourthRowChecked
  infer_instance

private def thirdRowChecked (b c p q : ℕ) (row : ThirdTraversalRow) : Prop :=
  let T := nearPrefixProducts b c [p,q,row.r]
  lowerThreshold T = row.floor ∧ scaledCritical T seventhMaximum 3 = row.critical ∧
    (rawList b c (fun d => d = p ∨ d = q ∨ d = row.r)).all (fun s =>
      decide ((s ≤ row.critical ∧ fourthGuard b c p q row.r row.floor s) →
        row.fourthRows.any (fun fr => decide (fr.s = s)) = true)) = true ∧
    row.fourthRows.all (fun fr => decide (fourthRowChecked b c p q row.r fr)) = true

private instance (b c p q : ℕ) (row : ThirdTraversalRow) : Decidable (thirdRowChecked b c p q row) := by
  unfold thirdRowChecked
  infer_instance

/-- The next-stage checks attached to an exceptional pair. -/
def pairRowChecked (b c : ℕ) (row : PairTraversalRow) : Prop :=
  let S := nearPrefixProducts b c [row.p,row.q]
  lowerThreshold S = row.floor ∧ scaledCritical S seventhMaximum 4 = row.critical ∧
    (rawList b c (fun d => d = row.p ∨ d = row.q)).all (fun r =>
      decide ((r ≤ row.critical ∧ thirdGuard b c row.p row.q row.floor r) →
        row.thirdRows.any (fun tr => decide (tr.r = r)) = true)) = true ∧
    row.thirdRows.all (fun tr => decide (thirdRowChecked b c row.p row.q tr)) = true

instance (b c : ℕ) (row : PairTraversalRow) : Decidable (pairRowChecked b c row) := by
  unfold pairRowChecked
  infer_instance

/-- The checked traversal supplies a window when the three earlier comparisons all leave candidates. -/
theorem seventh_exception_of_checked_row {b c p q r s t : ℕ}
    (hChecked : ∀ row ∈ pairTraversalRows b c, pairRowChecked b c row)
    (hPair : (p,q) ∈ exceptionalPairList b c)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hrCut : r < remainingCountCutoff 7 (nearPrefixProducts b c [p,q]))
    (hsCut : s < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r]))
    (htCut : t < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s]))
    (hrSmall : r ≤ scaledCritical (nearPrefixProducts b c [p,q]) seventhMaximum 4)
    (hsSmall : s ≤ scaledCritical (nearPrefixProducts b c [p,q,r]) seventhMaximum 3)
    (htSmall : t ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s]) seventhMaximum 2) :
    ∃ e ∈ exceptionPrefixes b c, e.p = p ∧ e.q = q ∧ e.r = r ∧ e.s = s ∧ e.t = t ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]) = e.floor ∧
      criticalLower (nearPrefixProducts b c [p,q,r,s,t]) seventhMaximum = e.critical := by
  obtain ⟨pair,hPairRow,hPQ⟩ := List.mem_map.mp hPair
  have ⟨hP,hQ⟩ : pair.p = p ∧ pair.q = q := Prod.mk.inj hPQ
  obtain ⟨hFloor,hCritical,hCompleteR,hThird⟩ := hChecked pair hPairRow
  simp only [hP,hQ] at hFloor hCritical hCompleteR hThird
  obtain ⟨hRList,hRGuard⟩ := third_mem_data hr hrCut
  rw [hFloor] at hRGuard
  have hRBelow : r ≤ pair.critical := hCritical ▸ hrSmall
  have hRImp := of_decide_eq_true (List.all_eq_true.mp hCompleteR r hRList)
  obtain ⟨third,hThirdMem,hRValue⟩ := List.any_eq_true.mp (hRImp ⟨hRBelow,hRGuard⟩)
  have hR : third.r = r := of_decide_eq_true hRValue
  have hThirdCheck := of_decide_eq_true (List.all_eq_true.mp hThird third hThirdMem)
  obtain ⟨hThirdFloor,hThirdCritical,hCompleteS,hFourth⟩ := hThirdCheck
  simp only [hR] at hThirdFloor hThirdCritical hCompleteS hFourth
  obtain ⟨hSList,hSGuard⟩ := fourth_mem_data hs hsCut
  rw [hThirdFloor] at hSGuard
  have hSBelow : s ≤ third.critical := hThirdCritical ▸ hsSmall
  have hSImp := of_decide_eq_true (List.all_eq_true.mp hCompleteS s hSList)
  obtain ⟨fourth,hFourthMem,hSValue⟩ := List.any_eq_true.mp (hSImp ⟨hSBelow,hSGuard⟩)
  have hS : fourth.s = s := of_decide_eq_true hSValue
  have hFourthCheck := of_decide_eq_true (List.all_eq_true.mp hFourth fourth hFourthMem)
  obtain ⟨hFourthFloor,hFourthCritical,hCompleteT,hAnnotations⟩ := hFourthCheck
  simp only [hS] at hFourthFloor hFourthCritical hCompleteT
  have hTGuard := fifth_mem_data ht htCut
  have hTLo : max s (lowerThreshold (nearPrefixProducts b c [p,q,r,s])) < t :=
    max_lt_iff.mpr ⟨hTGuard.1.1,hTGuard.1.2.1⟩
  have hTList := fifth_mem_window ht hTLo htSmall
  rw [hFourthFloor,hFourthCritical] at hTList
  rw [hFourthFloor] at hTGuard
  have hTImp := of_decide_eq_true (List.all_eq_true.mp hCompleteT t hTList)
  obtain ⟨entry,hEntry,hFields⟩ := List.any_eq_true.mp (hTImp hTGuard)
  have ⟨hEp,hEq,hEr,hEs,hEt⟩ :
      entry.p = p ∧ entry.q = q ∧ entry.r = r ∧ entry.s = s ∧ entry.t = t :=
    of_decide_eq_true hFields
  have hProof := of_decide_eq_true (List.all_eq_true.mp hAnnotations entry hEntry)
  obtain ⟨hEFloor,hECrit⟩ := hProof
  simp only [hEp,hEq,hEr,hEs,hEt] at hEFloor hECrit
  have hSlice : entry ∈ ((exceptionBlocks b c).filter fun block =>
      decide (block.p = p ∧ block.q = q)).flatMap SeventhExceptionBlock.rows :=
    List.mem_of_mem_drop (List.mem_of_mem_take hEntry)
  obtain ⟨block,hBlock,hEntryMem⟩ := List.mem_flatMap.mp hSlice
  have hMember : entry ∈ exceptionPrefixes b c :=
    List.mem_flatMap.mpr ⟨block,(List.mem_filter.mp hBlock).1,hEntryMem⟩
  exact ⟨entry,hMember,hEp,hEq,hEr,hEs,hEt,hEFloor,hECrit⟩

end OMA.Erdos1052Z11NearExactTenSeventhThresholds
