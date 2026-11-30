import Erdos1052Z11NearExactTwelveBeforeEighthVerifiedChecks
import Erdos1052Z11NearExactTwelveSeventhCandidateCases
import Erdos1052Z11ExcludeNearExactTen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveBeforeEighth

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (excludedFactor)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList beforeSixthTable)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases (nearExactTwelveSeventhCandidates)
open OMA.Erdos1052Z11NearEightCandidates (nearEightCoreList nearEightCoreCandidates)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreList nearFifthHighCoreCandidates)
open OMA.Erdos1052Z11NearExactTenSixthCoreCandidates
  (nearExactTenSixthHighCoreList nearExactTenSixthHighCoreCandidates)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases (nearExactTenSixthCoreCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCoreCandidates (nearExactTwelveSixthHighCoreCandidates)
open OMA.Erdos1052Z11NearExactTwelveSeventhCoreWindows
  (seventhCoreTree seventh_core_tree_mem_iff)
open private highCoreList from Erdos1052Z11NearExactTwelveSixthCoreCandidates
open private first_five_covered from Erdos1052Z11ExcludeNearExactTen

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private def sixthCoreList (b c : ℕ) : List ℕ :=
  ((nearEightCoreList b c 4 ++ nearFifthHighCoreList b c) ++ nearExactTenSixthHighCoreList b c) ++
    highCoreList b c

private theorem mem_sixth_core_list {b c x : ℕ} :
    x ∈ nearExactTenSixthCoreCandidates b c ∪ nearExactTwelveSixthHighCoreCandidates b c →
      x ∈ sixthCoreList b c := by
  intro h
  simpa only [sixthCoreList, nearExactTenSixthCoreCandidates, nearEightCoreCandidates,
    nearFifthHighCoreCandidates, nearExactTenSixthHighCoreCandidates,
    nearExactTwelveSixthHighCoreCandidates, Finset.mem_union, List.mem_toFinset, List.mem_append] using h

/-- Certify the table inclusions for the component lists without forming their unions. -/
private theorem checked_table_lists {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (beforeSixthList b c).all (beforeSeventhTree b c).contains = true ∧
    (sixthCoreList b c).all (parentCoverCheck (beforeSeventhTree b c) c) = true ∧
    (beforeSeventhList b c).all (beforeEighthTree b c).contains = true ∧
    (seventhCoreTree b c).toList.all (beforeEighthTree b c).contains = true ∧
    (seventhParentRows b c).map Prod.fst = beforeSeventhList b c := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- The seven ordered exterior values lie in the static cover. -/
theorem before_eighth_of_catalogs {b c p q r s t u v : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hu : u ∈ nearExactTwelveSixthCandidates b c p q r s t)
    (hv : v ∈ nearExactTwelveSeventhCandidates b c p q r s t u) :
    ({p,q,r,s,t,u,v} : Finset ℕ) ⊆ beforeEighthTable b c := by
  obtain ⟨hBase,hSixthCore,hPrior,hSeventhCore,hRows⟩ := checked_table_lists hb hc
  have hFive {d : ℕ} (hd : d ∈ [p,q,r,s,t]) : d ∈ beforeSixthTable b c :=
    first_five_covered hb hc hp hq hr hs ht
      (by simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
        List.not_mem_nil, or_false] using hd)
  have hFiveSeventh {d : ℕ} (hd : d ∈ [p,q,r,s,t]) : d ∈ beforeSeventhList b c :=
    CoreTree.mem_of_contains (List.all_eq_true.mp hBase d (List.mem_toFinset.mp (hFive hd)))
  have huPrior : u ∈ beforeSeventhList b c := by
    obtain ⟨hCandidates,_,_,_,hExcluded,_⟩ := Finset.mem_filter.mp hu
    rcases Finset.mem_union.mp hCandidates with hCore | hSource
    · exact parent_mem_of_check
        (List.all_eq_true.mp hSixthCore u (mem_sixth_core_list hCore)) hExcluded
    · obtain ⟨d,hd,huSrc⟩ := Finset.mem_biUnion.mp hSource
      have hdList : d ∈ [p,q,r,s,t] := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
          List.not_mem_nil, or_false] using hd
      have hdTable := hFive hdList
      exact sixth_source_mem_checked hb hc hdTable huSrc hExcluded
        (List.all_eq_true.mp (sixth_parent_checks hb hc) d (List.mem_toFinset.mp hdTable))
  have hvFinal : v ∈ beforeEighthTable b c := by
    obtain ⟨hCandidates,_,_,_,_,hExcluded,_⟩ := Finset.mem_filter.mp hv
    rcases Finset.mem_union.mp hCandidates with hCore | hSource
    · have hvIndex := (seventh_core_tree_mem_iff hb hc).mpr ⟨hCore,hExcluded⟩
      exact mem_before_eighth_table.mpr (CoreTree.mem_of_contains
        (List.all_eq_true.mp hSeventhCore v hvIndex))
    · obtain ⟨d,hd,hvSrc⟩ := Finset.mem_biUnion.mp hSource
      have hdList := List.mem_toFinset.mp hd
      change d ∈ ([p,q,r,s,t] ++ [u]) at hdList
      have hdPrior : d ∈ beforeSeventhList b c := by
        rcases List.mem_append.mp hdList with hEarly | hLast
        · exact hFiveSeventh hEarly
        · rcases List.mem_singleton.mp hLast with rfl
          exact huPrior
      have hdKey : d ∈ (seventhParentRows b c).map Prod.fst := hRows.symm ▸ hdPrior
      obtain ⟨row,hRow,hKey⟩ := List.mem_map.mp hdKey
      exact seventh_source_mem_checked (hKey.symm ▸ hvSrc) hExcluded
        (List.all_eq_true.mp (seventh_parent_checks hb hc) row hRow)
  have hLift {d : ℕ} (hd : d ∈ beforeSeventhList b c) : d ∈ beforeEighthTable b c :=
    mem_before_eighth_table.mpr (CoreTree.mem_of_contains (List.all_eq_true.mp hPrior d hd))
  intro d hd
  have hdList : d ∈ [p,q,r,s,t,u,v] := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] using hd
  change d ∈ ([p,q,r,s,t] ++ [u,v]) at hdList
  rcases List.mem_append.mp hdList with hEarly | hLast
  · exact hLift (hFiveSeventh hEarly)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hLast
    rcases hLast with rfl | rfl
    · exact hLift huPrior
    · exact hvFinal

end OMA.Erdos1052Z11NearExactTwelveBeforeEighth
