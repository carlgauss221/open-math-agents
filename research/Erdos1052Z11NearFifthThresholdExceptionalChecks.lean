import Erdos1052Z11NearFifthThresholdData
import Erdos1052Z11NearFifthThresholdArithmetic

namespace OMA.Erdos1052Z11NearFifthThresholds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearEightCandidates
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors excludedFactor)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFourthThresholds (criticalLower)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

set_option maxRecDepth 23000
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
  q < r ∧ floor < r ∧ r < 256 * floor + 1 ∧ ¬ excludedFactor c ∣ r + 1 ∧
    ∀ d ∈ used, ¬ d ∣ r + 1

private instance (b c p q floor r : ℕ) : Decidable (thirdGuard b c p q floor r) := by
  unfold thirdGuard
  infer_instance

private def fourthGuard (b c p q r floor s : ℕ) : Prop :=
  let used := (insert q (insert p (availableFactors b c))).filter fun d =>
    d ∣ p + 1 ∨ d ∣ q + 1 ∨ d ∣ r + 1
  r < s ∧ floor < s ∧ s < 72 * floor + 1 ∧ ¬ excludedFactor c ∣ s + 1 ∧
    ∀ d ∈ used, ¬ d ∣ s + 1

private instance (b c p q r floor s : ℕ) : Decidable (fourthGuard b c p q r floor s) := by
  unfold fourthGuard
  infer_instance

private theorem third_mem_data {b c p q r : ℕ} (hr : r ∈ nearThirdCandidates b c p q) :
    r ∈ rawList b c (fun d => d = p ∨ d = q) ∧
      thirdGuard b c p q (lowerThreshold (afterTwo b c p q)) r := by
  unfold nearThirdCandidates at hr
  obtain ⟨hRaw,hGuard⟩ := Finset.mem_filter.mp hr
  exact ⟨raw_list_mem hRaw,hGuard⟩

private theorem fourth_mem_data {b c p q r s : ℕ} (hs : s ∈ nearFourthCandidates b c p q r) :
    s ∈ rawList b c (fun d => d = p ∨ d = q ∨ d = r) ∧
      fourthGuard b c p q r (lowerThreshold (extendProducts (afterTwo b c p q) r)) s := by
  unfold nearFourthCandidates at hs
  obtain ⟨hRaw,hGuard⟩ := Finset.mem_filter.mp hs
  exact ⟨raw_list_mem hRaw,hGuard⟩

private def thirdRowChecked (b c p q : ℕ) (row : ThirdRow) : Prop :=
  let T := extendProducts (afterTwo b c p q) row.value
  lowerThreshold T = row.floor ∧ criticalLower T fifthMaximum = row.critical ∧
    (rawList b c (fun d => d = p ∨ d = q ∨ d = row.value)).all (fun s =>
      decide (fourthGuard b c p q row.value row.floor s → row.critical < s)) = true

private instance (b c p q : ℕ) (row : ThirdRow) : Decidable (thirdRowChecked b c p q row) := by
  unfold thirdRowChecked
  infer_instance

private def pairRowChecked (b c : ℕ) (row : PairRow) : Prop :=
  let S := afterTwo b c row.first row.second
  lowerThreshold S = row.floor ∧ doubleCritical S fifthMaximum = row.critical ∧
    (rawList b c (fun d => d = row.first ∨ d = row.second)).all (fun r =>
      decide ((r ≤ row.critical ∧ thirdGuard b c row.first row.second row.floor r) →
        row.thirdRows.any (fun third => decide (third.value = r)) = true)) = true ∧
    row.thirdRows.all (fun third => decide (thirdRowChecked b c row.first row.second third)) = true

private instance (b c : ℕ) (row : PairRow) : Decidable (pairRowChecked b c row) := by
  unfold pairRowChecked
  infer_instance

private theorem checked_first_near (i : Fin (exceptionRows 57541523965341613 25364273089539473407).length) :
    pairRowChecked 57541523965341613 25364273089539473407 ((exceptionRows 57541523965341613 25364273089539473407).get i) := by
  fin_cases i <;> decide +kernel

private theorem checked_first_farther (i : Fin (exceptionRows 57541523965341613 40509232342592651263).length) :
    pairRowChecked 57541523965341613 40509232342592651263 ((exceptionRows 57541523965341613 40509232342592651263).get i) := by
  fin_cases i <;> decide +kernel

private theorem checked_second_near (i : Fin (exceptionRows 57541523968855453 25364273089539473407).length) :
    pairRowChecked 57541523968855453 25364273089539473407 ((exceptionRows 57541523968855453 25364273089539473407).get i) := by
  fin_cases i <;> decide +kernel

private theorem checked_second_farther (i : Fin (exceptionRows 57541523968855453 40509232342592651263).length) :
    pairRowChecked 57541523968855453 40509232342592651263 ((exceptionRows 57541523968855453 40509232342592651263).get i) := by
  fin_cases i <;> decide +kernel

private theorem checked_row {b c : ℕ} {row : PairRow} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hRow : row ∈ exceptionRows b c) : pairRowChecked b c row := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hRow
  rw [← hi]
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact checked_first_near i
  · exact checked_first_farther i
  · exact checked_second_near i
  · exact checked_second_farther i

/-- In a direct-check row, the fourth prime lies above the critical cutoff. -/
theorem fifth_exception_checks {b c p q r s : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hException : (p,q) ∈ exceptionalPairs b c)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (hBelow : r ≤ doubleCritical (afterTwo b c p q) fifthMaximum) :
    criticalLower (extendProducts (afterTwo b c p q) r) fifthMaximum < s := by
  obtain ⟨row,hRow,hPQ⟩ := List.mem_map.mp (List.mem_toFinset.mp hException)
  have ⟨hP,hQ⟩ : row.first = p ∧ row.second = q := Prod.mk.inj hPQ
  obtain ⟨hFloor,hDouble,hComplete,hFourth⟩ := checked_row hb hc hRow
  simp only [hP,hQ] at hFloor hDouble hComplete hFourth
  obtain ⟨hRList,hRGuard⟩ := third_mem_data hr
  rw [hFloor] at hRGuard
  have hRBelow : r ≤ row.critical := hDouble ▸ hBelow
  have hCompleteImp := of_decide_eq_true (List.all_eq_true.mp hComplete r hRList)
  have hFind := hCompleteImp ⟨hRBelow,hRGuard⟩
  obtain ⟨third,hThird,hValue⟩ := List.any_eq_true.mp hFind
  have hr' : third.value = r := of_decide_eq_true hValue
  have hChecked := of_decide_eq_true (List.all_eq_true.mp hFourth third hThird)
  obtain ⟨hThirdFloor,hThirdCrit,hSafe⟩ := hChecked
  simp only [hr'] at hThirdFloor hThirdCrit hSafe
  obtain ⟨hSList,hSGuard⟩ := fourth_mem_data hs
  rw [hThirdFloor] at hSGuard
  have hSafeImp := of_decide_eq_true (List.all_eq_true.mp hSafe s hSList)
  rw [hThirdCrit]
  exact hSafeImp hSGuard

end OMA.Erdos1052Z11NearFifthThresholds
