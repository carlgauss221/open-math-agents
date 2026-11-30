import Erdos1052Z11NearExactTenSeedFifthCover
import Erdos1052Z11NearExactTenSeedCoverFirstNear
import Erdos1052Z11NearExactTenSeedCoverFirstFarther
import Erdos1052Z11NearExactTenSeedCoverSecondNear
import Erdos1052Z11NearExactTenSeedCoverSecondFarther

namespace OMA.Erdos1052Z11NearExactTenSeedCover

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExactTenSeedCatalog (seedCatalog)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases (nearExactTenSixthCoreCandidates)
open OMA.Erdos1052Z11NearEightCandidates (nearEightCoreCandidates nearEightCoreList)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreCandidates nearFifthHighCoreList)
open OMA.Erdos1052Z11NearExactTenSixthCoreCandidates
  (nearExactTenSixthHighCoreCandidates nearExactTenSixthHighCoreList)
open OMA.Erdos1052Z11NearExactTenSeedCoverData
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList beforeSixthTable bases_before_sixth_subset)

set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option exponentiation.threshold 2048

private def listCovered (b c : ℕ) (values : List ℕ) : Bool :=
  values.all fun x => (x % 4 != 1) || (seedCoverValues b c).contains x

private theorem of_list_cover {b c x : ℕ} {xs : List ℕ}
    (hCover : listCovered b c xs = true) (hx : x ∈ xs.toFinset) (hm : x % 4 = 1) :
    x ∈ seedCoverTable b c := by
  have hRow := List.all_eq_true.mp hCover x (List.mem_toFinset.mp hx)
  apply List.mem_toFinset.mpr
  apply List.contains_iff_mem.mp
  simpa [hm] using hRow

private theorem check_static_cover {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    staticSeedCover b c (beforeSixthTable b c) := by
  have hCore : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      (insert c (coreWith2179742219647188991 b)).filter (fun x => x % 4 = 1)
        ⊆ seedCoverTable b c := by decide +kernel
  have hBefore : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      listCovered b c (beforeSixthList b c) = true := by decide +kernel
  have hLast1 : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      listCovered b c (nearEightCoreList b c 4) = true := by decide +kernel
  have hLast2 : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      listCovered b c (nearFifthHighCoreList b c) = true := by decide +kernel
  have hLast3 : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      listCovered b c (nearExactTenSixthHighCoreList b c) = true := by decide +kernel
  intro x hx
  obtain ⟨hx, hm⟩ := Finset.mem_filter.mp hx
  rcases Finset.mem_union.mp hx with hOld | hNew
  · rcases Finset.mem_union.mp hOld with hKnown | hExtra
    · exact hCore b hb c hc (Finset.mem_filter.mpr ⟨hKnown,hm⟩)
    · exact of_list_cover (hBefore b hb c hc) hExtra hm
  · unfold nearExactTenSixthCoreCandidates at hNew
    rcases Finset.mem_union.mp hNew with hSmall | hHigh
    · rcases Finset.mem_union.mp hSmall with hRank | hMid
      · exact of_list_cover (hLast1 b hb c hc) hRank hm
      · exact of_list_cover (hLast2 b hb c hc) hMid hm
    · exact of_list_cover (hLast3 b hb c hc) hHigh hm

private theorem check_source_cover {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    sourceSeedCover b c (beforeSixthTable b c) := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · rw [beforeSixthTable, show beforeSixthList 57541523965341613 25364273089539473407 =
        seedSourceGroupsFirstNear.flatten by decide +kernel]
    exact source_covered_FirstNear
  · rw [beforeSixthTable, show beforeSixthList 57541523965341613 40509232342592651263 =
        seedSourceGroupsFirstFarther.flatten by decide +kernel]
    exact source_covered_FirstFarther
  · rw [beforeSixthTable, show beforeSixthList 57541523968855453 25364273089539473407 =
        seedSourceGroupsSecondNear.flatten by decide +kernel]
    exact source_covered_SecondNear
  · rw [beforeSixthTable, show beforeSixthList 57541523968855453 40509232342592651263 =
        seedSourceGroupsSecondFarther.flatten by decide +kernel]
    exact source_covered_SecondFarther

/-- All relevant sixth source successors and all explicit earlier candidates are covered. -/
theorem seed_catalog_subset_cover {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    seedCatalog b c ⊆ seedCoverTable b c := by
  have hBefore := bases_before_sixth_subset hb hc
  have hStatic := check_static_cover hb hc
  have hSource := check_source_cover hb hc
  intro x hx
  unfold seedCatalog at hx
  obtain ⟨hx, hxMod⟩ := Finset.mem_filter.mp hx
  rcases Finset.mem_union.mp hx with hxStatic | hxSource
  · apply hStatic
    apply Finset.mem_filter.mpr
    refine ⟨?_,hxMod⟩
    rcases Finset.mem_union.mp hxStatic with hEarly | hSixth
    · rcases Finset.mem_union.mp hEarly with hCore | hPrefix
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hCore)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hBefore hPrefix))
    · exact Finset.mem_union_right _ hSixth
  · obtain ⟨d, hd, hdSource⟩ := Finset.mem_biUnion.mp hxSource
    exact hSource d (hBefore hd) (Finset.mem_filter.mpr ⟨hdSource,hxMod⟩)

end OMA.Erdos1052Z11NearExactTenSeedCover
