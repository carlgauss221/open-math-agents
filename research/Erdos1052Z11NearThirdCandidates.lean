import Erdos1052Z11NearSecondCandidates
import Erdos1052Z11NearThirdData

namespace OMA.Erdos1052Z11NearThirdCandidates

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates near_second_parent_mem)
open OMA.Erdos1052Z11NearMinimumSupport (excludedFactor availableFactors)
open OMA.Erdos1052Z11NearFourBounds (nearProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearThirdData (closeThirdLimit)
open OMA.Erdos1052Z11NearEightCandidates

/-- The third-minimum candidates after two fixed exterior primes. -/
def nearThirdCandidates (b c p q : ℕ) : Finset ℕ :=
  let core := nearEightCoreCandidates b c 4
  let withParent :=
    ((nearEightSourcePairs b c 4).filter fun pair => pair.1 = p ∨ pair.1 = q).image Prod.snd
  let used := (insert p (availableFactors b c)).filter fun d => d ∣ p + 1 ∨ d ∣ q + 1
  let floor := lowerThreshold (extendProducts (extendProducts (nearProducts b c) p) q)
  (core ∪ withParent).filter fun r =>
    q < r ∧ floor < r ∧ r < closeThirdLimit b c p q ∧ ¬ excludedFactor c ∣ r + 1 ∧
      ∀ d ∈ used, ¬ d ∣ r + 1

theorem near_third_candidate_of_catalogue {b c p q r : ℕ}
    (hCatalogue : r ∈ nearEightCoreCandidates b c 4 ∨
      (p,r) ∈ nearEightSourcePairs b c 4 ∨ (q,r) ∈ nearEightSourcePairs b c 4)
    (hqr : q < r)
    (hFloor : lowerThreshold (extendProducts (extendProducts (nearProducts b c) p) q) < r)
    (hHi : r < closeThirdLimit b c p q) (hExcluded : ¬ excludedFactor c ∣ r + 1)
    (hDisjoint : ∀ d ∈ insert p (availableFactors b c),
      (d ∣ p + 1 ∨ d ∣ q + 1) → ¬ d ∣ r + 1) :
    r ∈ nearThirdCandidates b c p q := by
  unfold nearThirdCandidates
  apply Finset.mem_filter.mpr
  refine ⟨?_, hqr, hFloor, hHi, hExcluded, ?_⟩
  · have supplied {d : ℕ} (hd : d = p ∨ d = q)
        (hPair : (d,r) ∈ nearEightSourcePairs b c 4) :
        r ∈ ((nearEightSourcePairs b c 4).filter fun pair =>
          pair.1 = p ∨ pair.1 = q).image Prod.snd :=
      Finset.mem_image.mpr ⟨(d,r), Finset.mem_filter.mpr ⟨hPair, hd⟩, rfl⟩
    rcases hCatalogue with hCore | hFirst | hSecond
    · exact Finset.mem_union_left _ hCore
    · exact Finset.mem_union_right _ (supplied (Or.inl rfl) hFirst)
    · exact Finset.mem_union_right _ (supplied (Or.inr rfl) hSecond)
  · intro d hd
    obtain ⟨hdFactors, hdDvd⟩ := Finset.mem_filter.mp hd
    exact hDisjoint d hdFactors hdDvd

theorem near_third_first_parent_mem {b c p : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hp : p ∈ nearMinimumCandidates b c) :
    p ∈ nearEightParents b c 4 :=
  near_eight_parent_at_fifth hb hc (near_second_parent_mem hb hc hp)

theorem near_third_second_parent_mem {b c p q : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hq : q ∈ nearSecondCandidates b c p) :
    q ∈ nearEightParents b c 4 := by
  unfold nearSecondCandidates at hq
  apply near_eight_parent_mem (i := 3) hb hc (by decide)
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hq).1 with hCore | hSource
  · exact Finset.mem_union_left _ hCore
  · obtain ⟨pair, hPair, hEq⟩ := Finset.mem_image.mp hSource
    exact Finset.mem_union_right _ <|
      Finset.mem_image.mpr ⟨pair, (Finset.mem_filter.mp hPair).1, hEq⟩

end OMA.Erdos1052Z11NearThirdCandidates
