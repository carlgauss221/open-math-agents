import Erdos1052Z11NearExactTwelveBeforeEighthRowsData
import Erdos1052Z11NearExactTwelveEighthSourceCache
import Erdos1052Z11NearExactTwelveSeventhSourceCache
import Erdos1052Z11NearExactTwelveSeventhCoreWindows
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveBeforeEighth

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (excludedFactor)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList beforeSixthTable)
open OMA.Erdos1052Z11NearExactTwelveEighthTraversal (cachedSixthSources eighth_source_cache_covers)
open OMA.Erdos1052Z11NearExactTwelveSeventhSourceCache
  (seventhSourceCacheAt seventh_source_cache_correct)
open OMA.Erdos1052Z11NearExactTwelveSeventhSourceCandidates
  (nearExactTwelveSeventhSourceCandidates nearExactTwelveSeventhSourceWindow
    nearExactTwelveSeventhRawSourceWindow seventhSourceFloor seventhSourceCap)
open private passesSeventhSourceSieve from Erdos1052Z11NearExactTwelveSeventhSourceCandidates

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

/-- Retain a candidate in the cover, or verify that it uses the close prime's assigned factor. -/
def parentCoverCheck (tree : CoreTree) (c x : ℕ) : Bool :=
  decide (excludedFactor c ∣ x + 1) || tree.contains x

theorem parent_mem_of_check {tree : CoreTree} {c x : ℕ}
    (hCheck : parentCoverCheck tree c x = true) (hExcluded : ¬ excludedFactor c ∣ x + 1) :
    x ∈ tree.toList := by
  simp only [parentCoverCheck, Bool.or_eq_true] at hCheck
  rcases hCheck with hDiv | hMem
  · exact (hExcluded (of_decide_eq_true hDiv)).elim
  · exact CoreTree.mem_of_contains hMem

def sixthParentCheck (b c d : ℕ) : Bool :=
  (cachedSixthSources d).all (parentCoverCheck (beforeSeventhTree b c) c)

theorem sixth_source_mem_checked {b c d x : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ beforeSixthTable b c)
    (hx : x ∈ OMA.Erdos1052Z11NearExactTwelveSixthSourceCandidates.nearExactTwelveSixthSourceCandidates d)
    (hExcluded : ¬ excludedFactor c ∣ x + 1) (hCheck : sixthParentCheck b c d = true) :
    x ∈ beforeSeventhList b c :=
  parent_mem_of_check (List.all_eq_true.mp hCheck x ((eighth_source_cache_covers hb hc hd).2 x hx)) hExcluded

/-- Use the exact old cache when present. Otherwise check the gcd-prefiltered
window and apply Fermat only to values absent from the new cover. -/
def seventhParentCheck (b c : ℕ) (row : ℕ × Option ℕ) : Bool :=
  let check := parentCoverCheck (beforeEighthTree b c) c
  match row.2 with
  | some i =>
    match seventhSourceCacheAt b c i with
    | some (d, xs) => decide (d = row.1) && xs.all check
    | none => false
  | none =>
    (nearExactTwelveSeventhRawSourceWindow b c row.1 seventhSourceFloor (seventhSourceCap - 1)).all
      fun x => check x || !(decide (passesSeventhSourceSieve x))

theorem seventh_source_mem_checked {b c x : ℕ} {row : ℕ × Option ℕ}
    (hx : x ∈ nearExactTwelveSeventhSourceCandidates b c row.1)
    (hExcluded : ¬ excludedFactor c ∣ x + 1) (hCheck : seventhParentCheck b c row = true) :
    x ∈ beforeEighthTable b c := by
  apply mem_before_eighth_table.mpr
  rcases row with ⟨d,index⟩
  cases index with
  | none =>
    have hRaw : x ∈ nearExactTwelveSeventhSourceWindow b c d seventhSourceFloor (seventhSourceCap - 1) :=
      List.mem_toFinset.mp hx
    have ⟨hWindow,hFermat⟩ := List.mem_filter.mp hRaw
    have hAt := List.all_eq_true.mp hCheck x hWindow
    simp only [Bool.or_eq_true] at hAt
    rcases hAt with hIn | hFail
    · exact parent_mem_of_check hIn hExcluded
    · simp [hFermat] at hFail
  | some index =>
    unfold seventhParentCheck at hCheck
    dsimp only at hCheck
    cases hAt : seventhSourceCacheAt b c index with
    | none => simp [hAt] at hCheck
    | some data =>
      rcases data with ⟨key,xs⟩
      rw [hAt] at hCheck
      simp only [Bool.and_eq_true] at hCheck
      obtain ⟨hKey,hAll⟩ := hCheck
      have hEq : key = d := of_decide_eq_true hKey
      subst key
      have hxIn : x ∈ xs := List.mem_toFinset.mp ((seventh_source_cache_correct hAt).symm ▸ hx)
      exact parent_mem_of_check (List.all_eq_true.mp hAll x hxIn) hExcluded

theorem all_of_parent_slice {α : Type} {xs : List α} {test : α → Bool} {i k : ℕ}
    (hChunk : (((xs.drop i).take k).all test) = true)
    (hRest : (xs.drop (i+k)).all test = true) : (xs.drop i).all test = true := by
  calc
    _ = (((xs.drop i).take k) ++ (xs.drop i).drop k).all test := by rw [List.take_append_drop]
    _ = true := by simp only [List.all_append,hChunk,List.drop_drop,hRest,Bool.and_self]

end OMA.Erdos1052Z11NearExactTwelveBeforeEighth
