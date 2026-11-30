import Erdos1052Z11NearExactTwelveEighthCriticalHeads
import Erdos1052Z11NearExactTwelveEighthCriticalGap
import Erdos1052Z11NearExactTwelveEighthBroadCatalogData
import Erdos1052Z11NearExactTwelveBeforeEighth
import Erdos1052Z11NearExactTwelveSeventhCoreWindows
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (coreTreeWindow rawGcdSourceWindow)
open OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog (WTree)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth
  (beforeEighthTree beforeEighthTable mem_before_eighth_table)
open OMA.Erdos1052Z11NearExactTwelveSeventhCoreWindows
  (seventhCoreTree seventh_core_tree_valid seventh_core_tree_mem_iff)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases
  (nearExactTwelveSeventhCandidates seventhUsedFactors)
open OMA.Erdos1052Z11NearExactTwelveSeventhSourceCandidates
  (nearExactTwelveSeventhSourceCandidates nearExactTwelveSeventhRawSourceWindow
    nearExactTwelveSeventhSourceWindow seventhSourceCap seventhSourceFloor)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSeventhThresholds (scaledCritical)
open OMA.Erdos1052Z11NearFourthThresholds (criticalLower)
open OMA.Erdos1052Z11NearMinimumSupport (excludedFactor)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open private before_eighth_valid from Erdos1052Z11NearExactTwelveBeforeEighthData
open private mem_core_tree_window from Erdos1052Z11NearExactTenSeedCoreIndex
open private gcdWindowCandidate from Erdos1052Z11NearExactTenSeedRawSourceWindow

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem contains_of_mem {tree : CoreTree} {x a b : ℕ}
    (hValid : tree.valid a b = true) (hx : x ∈ tree.toList) :
    tree.contains x = true := by
  induction tree generalizing a b with
  | leaf xs => exact List.contains_iff_mem.mpr hx
  | branch size pivot left right ihLeft ihRight =>
    simp only [CoreTree.valid, Bool.and_eq_true] at hValid
    rcases List.mem_append.mp hx with hL | hR
    · have h := (CoreTree.valid_spec hValid.2.1).2.2 x hL
      simpa only [CoreTree.contains, if_pos h.2] using ihLeft hValid.2.1 hL
    · have h := (CoreTree.valid_spec hValid.2.2).2.2 x hR
      simpa only [CoreTree.contains, if_neg (not_lt_of_ge h.1)] using ihRight hValid.2.2 hR

private theorem dvd_of_raw_source {aMax jCount cap d lo hi x : ℕ}
    (hx : x ∈ rawGcdSourceWindow aMax jCount cap d lo hi) : d ∣ x + 1 := by
  unfold rawGcdSourceWindow at hx
  obtain ⟨j,_,hRow⟩ := List.mem_flatMap.mp hx
  obtain ⟨i,_,hAt⟩ := List.mem_filterMap.mp hRow
  simp only [gcdWindowCandidate] at hAt
  split at hAt
  · rename_i hTest
    let low := ((lo + 1) / (11 ^ j * d)).log2
    have hForm : 2 ^ (i + low + 1) * 11 ^ j * d - 1 = x := Option.some.inj hAt
    have hPos : 0 < x := by
      rw [← hForm]
      exact (by decide : 0 < 41000000000000000000).trans (hTest.1)
    have hSucc : x + 1 = 2 ^ (i + low + 1) * 11 ^ j * d := by omega
    rw [hSucc]
    exact dvd_mul_left _ _
  · contradiction

private theorem parent_dvd_of_seventh_source {b c d x : ℕ}
    (hx : x ∈ nearExactTwelveSeventhSourceCandidates b c d) : d ∣ x + 1 := by
  have hxWindow : x ∈ nearExactTwelveSeventhSourceWindow b c d seventhSourceFloor (seventhSourceCap - 1) :=
    List.mem_toFinset.mp hx
  have hRaw := (List.mem_filter.mp hxWindow).1
  unfold nearExactTwelveSeventhRawSourceWindow at hRaw
  rcases List.mem_append.mp hRaw with hSingle | hMixed
  · exact dvd_of_raw_source hSingle
  · obtain ⟨f,_,hf⟩ := List.mem_flatMap.mp hMixed
    exact (dvd_mul_right d f).trans (dvd_of_raw_source hf)

/-- Every possible seventh exterior lies among these bounded entries of the earlier cover. -/
def criticalSeventhChoices (b c u : ℕ) (prior : List ℕ) (R6 : ℕ × ℕ) : List ℕ :=
  let lo := max u (lowerThreshold R6)
  let hi := min (stageCut 5 2 R6) (851 * 10 ^ 27 - 1)
  let U := prior.toFinset
  let used := seventhUsedFactors b c U
  ((coreTreeWindow (beforeEighthTree b c) lo hi).filter fun v =>
    (seventhCoreTree b c).contains v || prior.any (fun d => decide (d ∣ v + 1))).filter fun v => decide (¬ excludedFactor c ∣ v + 1 ∧ ∀ d ∈ used, ¬ d ∣ v + 1)

theorem critical_seventh_mem {b c p q r s t u v : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hv : v ∈ nearExactTwelveSeventhCandidates b c p q r s t u)
    (hvTable : v ∈ beforeEighthTable b c)
    (hvCrit : v ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s,t,u]) criticalK 2) :
    v ∈ criticalSeventhChoices b c u [p,q,r,s,t,u] (nearPrefixProducts b c [p,q,r,s,t,u]) := by
  obtain ⟨hAlgebra,hu,hT,hCount,hCap,hExcluded,hUsed⟩ := Finset.mem_filter.mp hv
  have hRange := mem_core_tree_window (before_eighth_valid b c) (mem_before_eighth_table.mp hvTable)
    (max_lt_iff.mpr ⟨hu,hT⟩) (le_min (le_stage_cut hCount hvCrit) (Nat.le_sub_one_of_lt hCap))
  have hSupport : ((seventhCoreTree b c).contains v ||
      ([p,q,r,s,t,u] : List ℕ).any (fun d => decide (d ∣ v + 1))) = true := by
    rcases Finset.mem_union.mp hAlgebra with hCore | hSource
    · have hMem := (seventh_core_tree_mem_iff hb hc).mpr ⟨hCore,hExcluded⟩
      exact Bool.or_eq_true_iff.mpr (Or.inl (contains_of_mem (seventh_core_tree_valid hb hc) hMem))
    · obtain ⟨d,hd,hShape⟩ := Finset.mem_biUnion.mp hSource
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
        ⟨d,List.mem_toFinset.mp hd,decide_eq_true (parent_dvd_of_seventh_source hShape)⟩))
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hRange,hSupport⟩,decide_eq_true ⟨hExcluded,hUsed⟩⟩

def criticalEighthUpper (R7 : ℕ × ℕ) : ℕ :=
  min (criticalLower R7 criticalK) (min (remainingCountCutoff 4 R7 - 1) (201 * 10 ^ 29 - 1))

/-- Certify the window as soon as the seventh entry is chosen. -/
def seventhLeafCheck (tree : CoreTree) (R6 : ℕ × ℕ) (v : ℕ) : Bool :=
  let R7 := extendProducts R6 v
  let T7 := lowerThreshold R7
  if T7 ≤ 5 * 10 ^ 30 then coreGapOK tree (max v T7) (criticalEighthUpper R7) else true

theorem seventh_leaf_excludes {tree : CoreTree} {R6 : ℕ × ℕ} {v w a b : ℕ}
    (hValid : tree.valid a b = true) (hCheck : seventhLeafCheck tree R6 v = true)
    (hT7 : lowerThreshold (extendProducts R6 v) ≤ 5 * 10 ^ 30)
    (hw : w ∈ tree.toList)
    (hLo : max v (lowerThreshold (extendProducts R6 v)) < w)
    (hCap : w < 201 * 10 ^ 29) (hCount : w < remainingCountCutoff 4 (extendProducts R6 v)) :
    criticalLower (extendProducts R6 v) criticalK < w := by
  have hOK : coreGapOK tree (max v (lowerThreshold (extendProducts R6 v)))
      (criticalEighthUpper (extendProducts R6 v)) = true := by
    simpa only [seventhLeafCheck, if_pos hT7] using hCheck
  have hGap := core_gap_excludes hValid hOK hw hLo
  by_contra! hHi
  exact (Nat.not_le_of_gt hGap)
    (le_min hHi (le_min (Nat.le_sub_one_of_lt hCount) (Nat.le_sub_one_of_lt hCap)))

end OMA.Erdos1052Z11NearExactTwelveEighthCritical
