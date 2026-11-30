import Erdos1052Z11NearExactTenSeedFifthBlocks
import Erdos1052Z11NearExactTenSeedCatalog

namespace OMA.Erdos1052Z11NearExactTenSeedFifthCover

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSeedCatalog (basesBeforeFifth basesBeforeSixth)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidateList nearMinimumCandidates)
open OMA.Erdos1052Z11NearEightCandidates
  (nearEightCandidates nearEightCoreList nearEightSourceList)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreList nearFifthHighCoreCandidates)

set_option maxRecDepth 23000
set_option maxHeartbeats 10000000

private def earlyLists (b c : ℕ) : List (List ℕ) :=
  [nearMinimumCandidateList b c,
    nearEightCoreList b c 3, (nearEightSourceList b c 3).map Prod.snd,
    nearEightCoreList b c 4, (nearEightSourceList b c 4).map Prod.snd]

private theorem early_lists_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (earlyLists b c).all (fun row => row.all (beforeFifthList b c).contains) = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  all_goals decide +kernel

private theorem before_fifth_mem {b c x : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hx : x ∈ basesBeforeFifth b c) : x ∈ beforeFifthList b c := by
  have hRows := List.all_eq_true.mp (early_lists_checked hb hc)
  have row_mem (row : List ℕ) (hRow : row ∈ earlyLists b c) (hxRow : x ∈ row) :
      x ∈ beforeFifthList b c :=
    List.contains_iff_mem.mp (List.all_eq_true.mp (hRows row hRow) x hxRow)
  have rank_mem (i : Fin 5) (hCore : nearEightCoreList b c i ∈ earlyLists b c)
      (hSource : (nearEightSourceList b c i).map Prod.snd ∈ earlyLists b c)
      (hRank : x ∈ nearEightCandidates b c i) : x ∈ beforeFifthList b c := by
    unfold nearEightCandidates at hRank
    rcases Finset.mem_union.mp hRank with hxCore | hxSource
    · exact row_mem _ hCore (List.mem_toFinset.mp hxCore)
    · obtain ⟨dx, hdx, heq⟩ := Finset.mem_image.mp hxSource
      exact row_mem _ hSource (List.mem_map.mpr ⟨dx, List.mem_toFinset.mp hdx, heq⟩)
  unfold basesBeforeFifth at hx
  rcases Finset.mem_union.mp hx with hFirst | hFour
  · rcases Finset.mem_union.mp hFirst with hMin | hThree
    · exact row_mem _ (by simp [earlyLists])
        (List.mem_toFinset.mp (show x ∈ nearMinimumCandidates b c from hMin))
    · exact rank_mem 3 (by simp [earlyLists]) (by simp [earlyLists]) hThree
  · exact rank_mem 4 (by simp [earlyLists]) (by simp [earlyLists]) hFour

private theorem fifth_core_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (nearFifthHighCoreList b c).all (beforeSixthList b c).contains = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  all_goals decide +kernel

/-- The literal table covers the earlier bases, the high core entries and all
computed fifth-minimum sources. -/
theorem bases_before_sixth_subset {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    basesBeforeSixth b c ⊆ beforeSixthTable b c := by
  intro x hx
  unfold basesBeforeSixth at hx
  rcases Finset.mem_union.mp hx with hBase | hSource
  · rcases Finset.mem_union.mp hBase with hBefore | hHigh
    · exact (before_fifth_parent_checked hb hc (before_fifth_mem hb hc hBefore)).1
    · exact List.mem_toFinset.mpr (List.contains_iff_mem.mp
        (List.all_eq_true.mp (fifth_core_checked hb hc) x
          (List.mem_toFinset.mp (show x ∈ nearFifthHighCoreCandidates b c from hHigh))))
  · obtain ⟨d, hd, hdx⟩ := Finset.mem_biUnion.mp hSource
    exact (before_fifth_parent_checked hb hc (before_fifth_mem hb hc hd)).2 hdx

end OMA.Erdos1052Z11NearExactTenSeedFifthCover
