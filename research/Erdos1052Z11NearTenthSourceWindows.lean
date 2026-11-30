import Erdos1052Z11NearTenthSourceCandidates
import Erdos1052Z11NearExactTenSeedCoreIndex
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTenthSourceWindows

open OMA.Erdos1052Z11NearTenthSourceCandidates
  (nearTenthSourceCap nearTenthRawSourceChoices nearTenthSourceChoices)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (rawGcdSourceWindow coreTreeWindow)
open private gcdWindowCandidate from Erdos1052Z11NearExactTenSeedRawSourceWindow
open private move_raw_source_window from Erdos1052Z11NearExactTwelveSeventhSourceCandidates
open private mixedSourceFactors mem_mixed_source_factors from Erdos1052Z11NearTenthSourceCandidates
open private mem_core_tree_window from Erdos1052Z11NearExactTenSeedCoreIndex

private theorem raw_source_member_data {aMax jCount cap d lo hi z : ℕ}
    (hz : z ∈ rawGcdSourceWindow aMax jCount cap d lo hi) :
    41000000000000000000 < z ∧ z < cap ∧ 2 * d ≤ z + 1 := by
  unfold rawGcdSourceWindow at hz
  obtain ⟨j, _, hRow⟩ := List.mem_flatMap.mp hz
  obtain ⟨i, _, hAt⟩ := List.mem_filterMap.mp hRow
  let a := i + ((lo + 1) / (11 ^ j * d)).log2 + 1
  change gcdWindowCandidate cap d a j = some z at hAt
  unfold gcdWindowCandidate at hAt
  dsimp only at hAt
  split at hAt
  · rename_i hTest
    have hForm := Option.some.inj hAt
    have hLo : 41000000000000000000 < z := hForm ▸ hTest.1
    have hHi : z < cap := hForm ▸ hTest.2.1
    have hTwo : 2 ≤ (2 : ℕ) ^ a :=
      Nat.pow_le_pow_right Nat.zero_lt_two (Nat.succ_pos _)
    have hScale : 2 ≤ (2 : ℕ) ^ a * 11 ^ j := hTwo.trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < (11 : ℕ))))
    have hSize := Nat.mul_le_mul_right d hScale
    exact ⟨hLo, hHi, by omega⟩
  · contradiction

private theorem source_choices_bounds {b c d lo hi z : ℕ}
    (hz : z ∈ nearTenthSourceChoices b c d lo hi) :
    41000000000000000000 < z ∧ z < nearTenthSourceCap := by
  have hRaw := (List.mem_filter.mp hz).1
  unfold nearTenthRawSourceChoices at hRaw
  rcases List.mem_append.mp hRaw with hPure | hMixed
  · exact ⟨(raw_source_member_data hPure).1, (raw_source_member_data hPure).2.1⟩
  · obtain ⟨f, _, hf⟩ := List.mem_flatMap.mp hMixed
    exact ⟨(raw_source_member_data hf).1, (raw_source_member_data hf).2.1⟩

/-- A retained source belongs to every interval containing its value. -/
theorem near_tenth_source_choices_move {b c d lo hi lo' hi' z : ℕ}
    (hz : z ∈ nearTenthSourceChoices b c d lo hi) (hLo : lo' < z) (hHi : z ≤ hi') :
    z ∈ nearTenthSourceChoices b c d lo' hi' := by
  obtain ⟨hRaw, hFermat⟩ := List.mem_filter.mp hz
  apply List.mem_filter.mpr
  refine ⟨?_, hFermat⟩
  unfold nearTenthRawSourceChoices at hRaw ⊢
  rcases List.mem_append.mp hRaw with hPure | hMixed
  · exact List.mem_append_left _ (move_raw_source_window hPure hLo hHi)
  · obtain ⟨f, hf, hValue⟩ := List.mem_flatMap.mp hMixed
    obtain ⟨_, hCap, hFactorSize⟩ := raw_source_member_data hValue
    have hf' : f ∈ mixedSourceFactors b c d hi' := mem_mixed_source_factors.mpr
      ⟨(mem_mixed_source_factors.mp hf).1,
        hFactorSize.trans (le_min (Nat.succ_le_of_lt hCap) (Nat.succ_le_succ hHi))⟩
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨f, hf', move_raw_source_window hValue hLo hHi⟩)

/-- Every local source also occurs in the full interval used to check the cache. -/
theorem near_tenth_source_choices_mem_global {b c d lo hi z : ℕ}
    (hz : z ∈ nearTenthSourceChoices b c d lo hi) :
    z ∈ nearTenthSourceChoices b c d 41000000000000000000 (nearTenthSourceCap - 1) := by
  obtain ⟨hLo, hHi⟩ := source_choices_bounds hz
  exact near_tenth_source_choices_move hz hLo (Nat.le_sub_one_of_lt hHi)

/-- Check the ordered tree and its coverage of the untrimmed source list for one owner. -/
def nearTenthSourceCacheCheck (b c : ℕ) (tree : ℕ → CoreTree) (d : ℕ) : Bool :=
  (tree d).valid 41000000000000000001 nearTenthSourceCap &&
    (nearTenthSourceChoices b c d 41000000000000000000 (nearTenthSourceCap - 1)).all
      ((tree d).contains)

/-- Read a window from the checked tree for an earlier prime. -/
def nearTenthCachedSourceWindow (tree : ℕ → CoreTree) (d lo hi : ℕ) : List ℕ :=
  coreTreeWindow (tree d) lo hi

/-- A checked cache covers the sources of its owner in any queried interval. -/
theorem near_tenth_cached_source_mem_window {b c d lo hi lo' hi' z : ℕ} {tree : ℕ → CoreTree}
    (hCheck : nearTenthSourceCacheCheck b c tree d = true)
    (hz : z ∈ nearTenthSourceChoices b c d lo hi) (hLo : lo' < z) (hHi : z ≤ hi') :
    z ∈ nearTenthCachedSourceWindow tree d lo' hi' := by
  simp only [nearTenthSourceCacheCheck, Bool.and_eq_true] at hCheck
  obtain ⟨hValid, hSource⟩ := hCheck
  have hzAll := near_tenth_source_choices_mem_global hz
  have hzTree := CoreTree.mem_of_contains (List.all_eq_true.mp hSource z hzAll)
  exact mem_core_tree_window hValid hzTree hLo hHi

#print axioms near_tenth_source_choices_move
#print axioms near_tenth_source_choices_mem_global
#print axioms near_tenth_cached_source_mem_window

end OMA.Erdos1052Z11NearTenthSourceWindows
