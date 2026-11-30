import Erdos1052Z11NearExactTwelveEighthCriticalSeventh
import Erdos1052Z11NearExactTwelveEighthBroadCatalogMembership
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSquareLateTraversal

open OMA.Erdos1052Z11NearExactTenSeedTraversal (coreTreeWindow)
open OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog (WTree w_tree_valid)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth
  (beforeEighthTree beforeEighthTable mem_before_eighth_table)
open OMA.Erdos1052Z11NearExactTwelveSeventhCoreWindows
  (seventhCoreTree seventh_core_tree_valid seventh_core_tree_mem_iff)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases
  (nearExactTwelveSeventhCandidates seventhUsedFactors)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearMinimumSupport (excludedFactor)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open private before_eighth_valid from Erdos1052Z11NearExactTwelveBeforeEighthData
open private mem_core_tree_window from Erdos1052Z11NearExactTenSeedCoreIndex
open private contains_of_mem parent_dvd_of_seventh_source from Erdos1052Z11NearExactTwelveEighthCriticalSeventh

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

/-- Seventh choices with the full five-factor count cutoff. -/
def squareSeventhChoices (b c u : ℕ) (prior : List ℕ) (R6 : ℕ × ℕ) : List ℕ :=
  let lo := max u (lowerThreshold R6)
  let hi := min (remainingCountCutoff 5 R6 - 1) (851 * 10 ^ 27 - 1)
  let used := seventhUsedFactors b c prior.toFinset
  ((coreTreeWindow (beforeEighthTree b c) lo hi).filter fun v =>
    (seventhCoreTree b c).contains v || prior.any (fun d => decide (d ∣ v + 1))).filter fun v =>
      decide (¬ excludedFactor c ∣ v + 1 ∧ ∀ d ∈ used, ¬ d ∣ v + 1)

theorem squareSeventh_mem {b c p q r s t u v : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hv : v ∈ nearExactTwelveSeventhCandidates b c p q r s t u)
    (hvTable : v ∈ beforeEighthTable b c) :
    v ∈ squareSeventhChoices b c u [p,q,r,s,t,u] (nearPrefixProducts b c [p,q,r,s,t,u]) := by
  obtain ⟨hAlgebra,hu,hT,hCount,hCap,hExcluded,hUsed⟩ := Finset.mem_filter.mp hv
  have hRange := mem_core_tree_window (before_eighth_valid b c) (mem_before_eighth_table.mp hvTable)
    (max_lt_iff.mpr ⟨hu,hT⟩)
    (le_min (Nat.le_sub_one_of_lt hCount) (Nat.le_sub_one_of_lt hCap))
  have hSupport : ((seventhCoreTree b c).contains v ||
      ([p,q,r,s,t,u] : List ℕ).any (fun d => decide (d ∣ v + 1))) = true := by
    rcases Finset.mem_union.mp hAlgebra with hCore | hSource
    · have hMem := (seventh_core_tree_mem_iff hb hc).mpr ⟨hCore,hExcluded⟩
      exact Bool.or_eq_true_iff.mpr (Or.inl (contains_of_mem (seventh_core_tree_valid hb hc) hMem))
    · obtain ⟨d,hd,hShape⟩ := Finset.mem_biUnion.mp hSource
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
        ⟨d,List.mem_toFinset.mp hd,decide_eq_true (parent_dvd_of_seventh_source hShape)⟩))
  exact List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨hRange,hSupport⟩,decide_eq_true ⟨hExcluded,hUsed⟩⟩

/-- The sorted eighth catalog restricted by abundance and the order of the critical ninth. -/
def squareEighthChoices (b c v : ℕ) (R7 : ℕ × ℕ) : List ℕ :=
  let T := lowerThreshold R7
  let hi := min (2 * T + 2) (min (remainingCountCutoff 4 R7 - 1) (201 * 10 ^ 29 - 1))
  coreTreeWindow (WTree b c) (max v T) hi

theorem squareEighth_mem {b c v w : ℕ} {R7 : ℕ × ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hw : w ∈ (WTree b c).toList)
    (hLo : max v (lowerThreshold R7) < w) (hOrder : w ≤ 2 * lowerThreshold R7 + 2)
    (hCount : w < remainingCountCutoff 4 R7) (hCap : w < 201 * 10 ^ 29) :
    w ∈ squareEighthChoices b c v R7 :=
  mem_core_tree_window (w_tree_valid hb hc) hw hLo
    (le_min hOrder (le_min (Nat.le_sub_one_of_lt hCount) (Nat.le_sub_one_of_lt hCap)))

/-- Apply a leaf test to all suffixes ending at the eighth exterior. -/
def squareAtSeventh (test : (ℕ × ℕ) → ℕ → Bool) (b c v : ℕ) (R6 : ℕ × ℕ) : Bool :=
  let R7 := extendProducts R6 v
  if lowerThreshold R7 ≤ 5 * 10 ^ 30 then
    (squareEighthChoices b c v R7).all (test R7)
  else true

def squareAtSixth (test : (ℕ × ℕ) → ℕ → Bool) (b c u : ℕ)
    (prior : List ℕ) (R6 : ℕ × ℕ) : Bool :=
  if lowerThreshold R6 ≤ 17 * 10 ^ 28 then
    (squareSeventhChoices b c u prior R6).all (fun v => squareAtSeventh test b c v R6)
  else true

theorem square_leaf_of_suffix_check {test : (ℕ × ℕ) → ℕ → Bool}
    {b c u v w : ℕ} {prior : List ℕ} {R6 : ℕ × ℕ}
    (hCheck : squareAtSixth test b c u prior R6 = true)
    (hT6 : lowerThreshold R6 ≤ 17 * 10 ^ 28)
    (hT7 : lowerThreshold (extendProducts R6 v) ≤ 5 * 10 ^ 30)
    (hv : v ∈ squareSeventhChoices b c u prior R6)
    (hw : w ∈ squareEighthChoices b c v (extendProducts R6 v)) :
    test (extendProducts R6 v) w = true := by
  rw [squareAtSixth, if_pos hT6] at hCheck
  have hV := List.all_eq_true.mp hCheck v hv
  rw [squareAtSeventh, if_pos hT7] at hV
  exact List.all_eq_true.mp hV w hw

end OMA.Erdos1052Z11NearSquareLateTraversal
