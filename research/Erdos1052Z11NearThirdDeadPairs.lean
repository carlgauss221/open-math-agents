import Erdos1052Z11NearThirdCandidates

namespace OMA.Erdos1052Z11NearThirdCandidates

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearEightCandidates
open OMA.Erdos1052Z11NearFourBounds (nearProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearThirdData (closeThirdLimit)
open OMA.Erdos1052Z11NearMinimumSupport (excludedFactor availableFactors)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def deadRows (b c : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if b = 57541523965341613 ∧ c = 25364273089539473407 then
    {(177917354031751407391, 60336654983836014215167, 263722304938159675827),
     (222800780807521697791, 45546842632128360292351, 203303346505019287302),
     (383634630657928331263, 30168330516741023596543, 147292020846386527229),
     (421232720687428272127, 30168330516741023596543, 142411673955248646011),
     (487300670404803166207, 30168330516741023596543, 136170031997299262068),
     (498650091216252698623, 30168330516741023596543, 135309453546579840112),
     (527497616439822516223, 30168330516741023596543, 133330885186228720393),
     (574669824898593973831, 30168330516741023596543, 130620754312058237377),
     (648147725985517666303, 30168330516741023596543, 127339501597668286943),
     (1197513616878056488663, 19606468684492554823507, 117055432182582221845)}
  else if b = 57541523965341613 ∧ c = 40509232342592651263 then
    {(70243201813508792023, 19606468684492554823507, 101198448590654852678),
     (81018465710462545231, 19606468684492554823507, 84925961720296011401),
     (104485412229994807747, 10953302443211727306751, 68933093002546596774),
     (111400390403704158943, 11514279657385052751871, 66201696019606889864),
     (117845041088275939327, 11514279657385052751871, 64117925284611432798),
     (177917354031751407391, 11514279657385052751871, 54167086925630306995),
     (202913604079687311403, 10953302443211727306751, 52221151948380565965),
     (222800780807521697791, 11514279657385052751871, 51036896727947414698)}
  else if b = 57541523968855453 ∧ c = 25364273089539473407 then
    {(177917354031751407391, 60336654983836014215167, 263722231128557121553),
     (222800780807521697791, 45546842632128360292351, 203303302641020195151),
     (383634630657928331263, 27869410607018449829887, 147351341988195898986),
     (421232720687428272127, 27869410607018449829887, 142467128411017567435),
     (487300670404803166207, 19606468684492554823507, 136501914452311034976),
     (527497616439822516223, 27869410607018449829887, 133379491871618173881),
     (574669824898593973831, 27869410607018449829887, 130667404740671991057),
     (648147725985517666303, 27869410607018449829887, 127383837306738234959),
     (891203123142730227457, 27869410607018449829887, 120903356155122237601),
     (921302829984080986111, 19606468684492554823507, 120589350083019600256),
     (935394667426513682431, 27869410607018449829887, 120133393448730185631),
     (942757631008264484863, 27869410607018449829887, 120013014707844677249),
     (1197513616878056488663, 19606468684492554823507, 117055417641311692122)}
  else if b = 57541523968855453 ∧ c = 40509232342592651263 then
    {(62331255119565671263, 27869410607018449829887, 123614973323361106261),
     (70243201813508792023, 19606468684492554823507, 101198437722222030628),
     (81018465710462545231, 19606468684492554823507, 84925954066089581352),
     (104485412229994807747, 10970302006087645134847, 68932415718205949111),
     (117845041088275939327, 11514279657385052751871, 64117920921682335097),
     (177917354031751407391, 11514279657385052751871, 54167083811834009418),
     (202913604079687311403, 10970302006087645134847, 52220763252951700522),
     (222800780807521697791, 11514279657385052751871, 51036893963630965401)}
  else
    ∅

/-- First and second exteriors whose third-minimum catalogue is empty. -/
def nearThirdDeadPairs (b c : ℕ) : Finset (ℕ × ℕ) :=
  (deadRows b c).image fun row => (row.1,row.2.1)

private def rawThirdList (b c p q : ℕ) : List ℕ :=
  nearEightCoreList b c 4 ++
    ((nearEightSourceList b c 4).filter fun pair =>
      decide (pair.1 = p ∨ pair.1 = q)).map Prod.snd

private def hasThirdCandidate (b c p q floor : ℕ) : Bool :=
  let used := (insert p (availableFactors b c)).filter fun d => d ∣ p + 1 ∨ d ∣ q + 1
  (rawThirdList b c p q).any fun r =>
    decide (q < r ∧ floor < r ∧ r < 256 * floor + 1 ∧ ¬ excludedFactor c ∣ r + 1 ∧
      ∀ d ∈ used, ¬ d ∣ r + 1)

private theorem hit_of_third_mem {b c p q r floor : ℕ}
    (hFloor : lowerThreshold (extendProducts (extendProducts (nearProducts b c) p) q) = floor)
    (hr : r ∈ nearThirdCandidates b c p q) :
    hasThirdCandidate b c p q floor = true := by
  unfold nearThirdCandidates at hr
  obtain ⟨hRaw, hqr, hLo, hHi, hExcluded, hDisjoint⟩ := Finset.mem_filter.mp hr
  unfold hasThirdCandidate
  apply List.any_eq_true.mpr
  refine ⟨r, ?_, ?_⟩
  · unfold rawThirdList
    apply List.mem_append.mpr
    rcases Finset.mem_union.mp hRaw with hCore | hSource
    · exact Or.inl (List.mem_toFinset.mp hCore)
    · obtain ⟨pair, hPair, hValue⟩ := Finset.mem_image.mp hSource
      obtain ⟨hListed, hParent⟩ := Finset.mem_filter.mp hPair
      exact Or.inr <| List.mem_map.mpr
        ⟨pair, List.mem_filter.mpr ⟨List.mem_toFinset.mp hListed, decide_eq_true hParent⟩, hValue⟩
  · apply decide_eq_true
    rw [hFloor] at hLo
    rw [closeThirdLimit, hFloor] at hHi
    exact ⟨hqr, hLo, hHi, hExcluded, hDisjoint⟩

private theorem certifies_dead {b c p q floor : ℕ}
    (hFloor : lowerThreshold (extendProducts (extendProducts (nearProducts b c) p) q) = floor)
    (hCheck : hasThirdCandidate b c p q floor = false) :
    nearThirdCandidates b c p q = ∅ := by
  ext r
  constructor
  · intro hr
    have hHit := hit_of_third_mem hFloor hr
    rw [hCheck] at hHit
    contradiction
  · intro hr
    simp at hr

private theorem checked_dead_rows :
    ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ row ∈ deadRows b c,
      lowerThreshold (extendProducts (extendProducts (nearProducts b c) row.1) row.2.1) = row.2.2 ∧
      hasThirdCandidate b c row.1 row.2.1 row.2.2 = false := by
  decide +kernel

theorem near_third_dead_pair_empty {b c p q : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hDead : (p,q) ∈ nearThirdDeadPairs b c) : nearThirdCandidates b c p q = ∅ := by
  obtain ⟨⟨p',q',floor⟩, hRow, hEq⟩ := Finset.mem_image.mp hDead
  have ⟨hp, hq⟩ : p' = p ∧ q' = q := Prod.mk.inj hEq
  subst p'
  subst q'
  obtain ⟨hFloor, hCheck⟩ := checked_dead_rows b hb c hc (p,q,floor) hRow
  exact certifies_dead hFloor hCheck

theorem near_third_dead_pair_counts :
    (nearThirdDeadPairs 57541523965341613 25364273089539473407).card = 10 ∧
    (nearThirdDeadPairs 57541523965341613 40509232342592651263).card = 8 ∧
    (nearThirdDeadPairs 57541523968855453 25364273089539473407).card = 13 ∧
    (nearThirdDeadPairs 57541523968855453 40509232342592651263).card = 8 := by
  decide +kernel

end OMA.Erdos1052Z11NearThirdCandidates
