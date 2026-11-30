import Erdos1052Z11NearMinimumCandidates
import Erdos1052Z11NearSecondData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSecondCandidates

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearFourBounds (nearProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearMinimumSupport (excludedFactor availableFactors)
open OMA.Erdos1052Z11NearSecondData (closeSecondLimit)
open OMA.Erdos1052Z11NearEightCandidates
open private minimum_candidates_eq from Erdos1052Z11NearMinimumCandidates

set_option maxRecDepth 23000
set_option maxHeartbeats 12000000

/-- The second-minimum candidates for a fixed first exterior prime. -/
def nearSecondCandidates (b c p : ℕ) : Finset ℕ :=
  let core := nearEightCoreCandidates b c 3
  let withParent := ((nearEightSourcePairs b c 3).filter fun pair => pair.1 = p).image Prod.snd
  let used := (availableFactors b c).filter fun d => d ∣ p + 1
  (core ∪ withParent).filter fun q =>
    p < q ∧ lowerThreshold (extendProducts (nearProducts b c) p) < q ∧
      q < closeSecondLimit b c p ∧ ¬ excludedFactor c ∣ q + 1 ∧
      ∀ d ∈ used, ¬ d ∣ q + 1

theorem near_second_candidate_of_catalogue {b c p q : ℕ}
    (hCatalogue : q ∈ nearEightCoreCandidates b c 3 ∨ (p,q) ∈ nearEightSourcePairs b c 3)
    (hpq : p < q) (hFloor : lowerThreshold (extendProducts (nearProducts b c) p) < q)
    (hHi : q < closeSecondLimit b c p) (hExcluded : ¬ excludedFactor c ∣ q + 1)
    (hDisjoint : ∀ d ∈ availableFactors b c, d ∣ p + 1 → ¬ d ∣ q + 1) :
    q ∈ nearSecondCandidates b c p := by
  unfold nearSecondCandidates
  apply Finset.mem_filter.mpr
  refine ⟨?_, hpq, hFloor, hHi, hExcluded, ?_⟩
  · rcases hCatalogue with hCore | hSource
    · exact Finset.mem_union_left _ hCore
    · exact Finset.mem_union_right _ <| Finset.mem_image.mpr
        ⟨(p,q), Finset.mem_filter.mpr ⟨hSource, rfl⟩, rfl⟩
  · intro d hd
    obtain ⟨hdFactors, hdDvd⟩ := Finset.mem_filter.mp hd
    exact hDisjoint d hdFactors hdDvd

theorem near_second_parent_mem {b c p : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hp : p ∈ nearMinimumCandidates b c) :
    p ∈ nearEightParents b c 3 := by
  rw [← minimum_candidates_eq hb hc] at hp
  exact near_eight_parent_mem (i := 1) hb hc (by decide)
    (Finset.mem_union_left _ (Finset.mem_filter.mp hp).1)

end OMA.Erdos1052Z11NearSecondCandidates
