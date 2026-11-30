import Erdos1052Z11NearExactTwelveSeventhCoreIndexData
import Erdos1052Z11NearExactTwelveSeventhCoreCandidates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveSeventhCoreWindows

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (excludedFactor)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearEightCandidates (nearEightCoreList nearEightCoreCandidates)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreList nearFifthHighCoreCandidates)
open OMA.Erdos1052Z11NearExactTenSixthCoreCandidates
  (nearExactTenSixthHighCoreList nearExactTenSixthHighCoreCandidates)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases (nearExactTenSixthCoreCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCoreCandidates (nearExactTwelveSixthHighCoreCandidates)
open OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates
  (nearExactTwelveSeventhCoreCandidates middleCoreList upperCoreList)
open private highCoreList from Erdos1052Z11NearExactTwelveSixthCoreCandidates
open private earlierCoreCandidates from Erdos1052Z11NearExactTwelveSeventhCoreCandidates

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private def filteredCoreList (b c : ℕ) : List ℕ :=
  (((((nearEightCoreList b c 4 ++ nearFifthHighCoreList b c) ++
    nearExactTenSixthHighCoreList b c) ++ highCoreList b c) ++
    middleCoreList b c) ++ upperCoreList b c).filter fun x => decide (¬ excludedFactor c ∣ x + 1)

private theorem seventh_core_index_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (seventhCoreTree b c).valid 0 (851 * 10 ^ 27) = true ∧
      (seventhCoreTree b c).toList = filteredCoreList b c := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  all_goals exact ⟨by decide +kernel, by decide +kernel⟩

theorem seventh_core_tree_valid {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (seventhCoreTree b c).valid 0 (851 * 10 ^ 27) = true :=
  (seventh_core_index_checked hb hc).1

/-- The tree indexes exactly the seventh core candidates whose successors do not
use the factor already supplied by the close prime. -/
theorem seventh_core_tree_mem_iff {b c x : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    x ∈ (seventhCoreTree b c).toList ↔
      x ∈ nearExactTwelveSeventhCoreCandidates b c ∧ ¬ excludedFactor c ∣ x + 1 := by
  rw [(seventh_core_index_checked hb hc).2]
  simp only [filteredCoreList, List.mem_filter, List.mem_append, decide_eq_true_eq,
    nearExactTwelveSeventhCoreCandidates, earlierCoreCandidates, nearExactTenSixthCoreCandidates,
    nearEightCoreCandidates, nearFifthHighCoreCandidates, nearExactTenSixthHighCoreCandidates,
    nearExactTwelveSixthHighCoreCandidates, Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
  tauto

private def indexedWindowOK (tree : CoreTree) (used : List ℕ) (start stop lo hi : ℕ) : Bool :=
  if hi ≤ lo then true
  else
    decide (start ≤ stop ∧ stop ≤ tree.size) &&
      ((if start = 0 then true
        else (tree.atIndex (start - 1)).all fun x => decide (x ≤ lo)) &&
        ((tree.atIndex stop).all (fun x => decide (hi < x)) &&
          (List.range (stop - start)).all fun i =>
            (tree.atIndex (start + i)).any fun x => used.any fun d => decide (d ∣ x + 1)))

/-- Check the entries indexed by `[start, stop)` and the adjacent bounds.
The indices are the upper insertion points of `lo` and `hi`. -/
def seventhCoreWindowOK (b c : ℕ) (used : List ℕ) (start stop lo hi : ℕ) : Bool :=
  indexedWindowOK (seventhCoreTree b c) used start stop lo hi

private theorem indexed_window_divisor {tree : CoreTree} {used : List ℕ}
    {a b start stop lo hi x : ℕ} (hValid : tree.valid a b = true)
    (hx : x ∈ tree.toList) (hOK : indexedWindowOK tree used start stop lo hi = true)
    (hLo : lo < x) (hHi : x ≤ hi) : ∃ d ∈ used, d ∣ x + 1 := by
  have hNonempty : ¬ hi ≤ lo := (hLo.trans_le hHi).not_ge
  unfold indexedWindowOK at hOK
  rw [if_neg hNonempty] at hOK
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOK
  obtain ⟨⟨hStart, hStop⟩, hPrev, hNext, hChecks⟩ := hOK
  obtain ⟨hLength, hSorted, _⟩ := CoreTree.valid_spec hValid
  rw [← hLength] at hStop
  have hOrder := List.pairwise_iff_getElem.mp hSorted
  have hMono (i j : ℕ) (hiIn : i < tree.toList.length) (hjIn : j < tree.toList.length)
      (hij : i ≤ j) : tree.toList[i] ≤ tree.toList[j] := by
    rcases Nat.lt_or_eq_of_le hij with hLt | rfl
    · exact (hOrder i j hiIn hjIn hLt).le
    · exact le_rfl
  have hIndex (i : ℕ) (hiIn : i < tree.toList.length) :
      tree.atIndex i = some tree.toList[i] :=
    (CoreTree.at_index_eq_get hValid i).trans (List.getElem?_eq_getElem hiIn)
  obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hx
  have hLower : start ≤ k := by
    by_contra! hBefore
    have hNZ : start ≠ 0 := by omega
    have hPrevIn : start - 1 < tree.toList.length := by omega
    rw [if_neg hNZ, hIndex (start - 1) hPrevIn, Option.all_some] at hPrev
    have hLe : x ≤ tree.toList[start - 1] := by
      simpa only [hAt] using hMono k (start - 1) hk hPrevIn (by omega)
    exact (not_le_of_gt hLo) (hLe.trans (of_decide_eq_true hPrev))
  have hUpper : k < stop := by
    by_contra! hAfter
    have hNextIn := hAfter.trans_lt hk
    rw [hIndex stop hNextIn, Option.all_some] at hNext
    have hLe : tree.toList[stop] ≤ x := by
      simpa only [hAt] using hMono stop k hNextIn hk hAfter
    exact (not_lt_of_ge hHi) ((of_decide_eq_true hNext).trans_le hLe)
  have hAtIndex := List.all_eq_true.mp hChecks (k - start) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hLower, hIndex k hk, hAt, Option.any_some] at hAtIndex
  obtain ⟨d, hd, hDiv⟩ := List.any_eq_true.mp hAtIndex
  exact ⟨d, hd, of_decide_eq_true hDiv⟩

/-- A candidate in a checked window uses a factor already assigned in the prefix. -/
theorem seventh_core_window_divisor {b c x start stop lo hi : ℕ} {used : List ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hx : x ∈ nearExactTwelveSeventhCoreCandidates b c)
    (hNotExcluded : ¬ excludedFactor c ∣ x + 1)
    (hOK : seventhCoreWindowOK b c used start stop lo hi = true)
    (hLo : lo < x) (hHi : x ≤ hi) : ∃ d ∈ used, d ∣ x + 1 :=
  indexed_window_divisor (seventh_core_tree_valid hb hc)
    ((seventh_core_tree_mem_iff hb hc).mpr ⟨hx, hNotExcluded⟩) hOK hLo hHi

theorem seventh_core_window_excludes {b c x start stop lo hi : ℕ} {used : List ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hx : x ∈ nearExactTwelveSeventhCoreCandidates b c)
    (hNotExcluded : ¬ excludedFactor c ∣ x + 1)
    (hOK : seventhCoreWindowOK b c used start stop lo hi = true)
    (hLo : lo < x) (hUsed : ∀ d ∈ used, ¬ d ∣ x + 1) : hi < x := by
  by_contra! hHi
  obtain ⟨d, hd, hDiv⟩ := seventh_core_window_divisor hb hc hx hNotExcluded hOK hLo hHi
  exact hUsed d hd hDiv

end OMA.Erdos1052Z11NearExactTwelveSeventhCoreWindows
