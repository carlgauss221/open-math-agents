import Erdos1052Z11NearExactTenSeedHeadData
import Erdos1052Z11NearExactTenSeedSpanData
import Erdos1052Z11NearExactTenSeedCoreIndex
import Erdos1052Z11NearExactTenSeedRawSourceWindow
import Erdos1052Z11NearExactTenSeedWindowRound
import Erdos1052Z11NearExactTenPrefixCuts

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearEightCandidates
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreList nearFifthHighCoreCandidates)
open OMA.Erdos1052Z11NearExactTenSixthCoreCandidates (nearExactTenSixthHighCoreList)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors excludedFactor)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases
  (nearExactTenSixthCandidates nearExactTenSixthCoreCandidates)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSeedWindowRound (roundedSeedWindowUpper)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

set_option maxRecDepth 31000
set_option maxHeartbeats 0

/-- The seeded cutoff computed from a previously checked threshold. -/
def seedCutAt (k floor : ℕ) : ℕ := k * (roundedSeedWindowUpper floor + 2)

def rawList (b c : ℕ) (hasParent : ℕ → Prop) [DecidablePred hasParent] : List ℕ :=
  nearEightCoreList b c 4 ++
    ((nearEightSourceList b c 4).filter fun pair => decide (hasParent pair.1)).map Prod.snd

theorem raw_list_mem {b c x : ℕ} {hasParent : ℕ → Prop} [DecidablePred hasParent]
    (hx : x ∈ nearEightCoreCandidates b c 4 ∪
      ((nearEightSourcePairs b c 4).filter fun pair => hasParent pair.1).image Prod.snd) :
    x ∈ rawList b c hasParent := by
  unfold rawList
  apply List.mem_append.mpr
  rcases Finset.mem_union.mp hx with hCore | hSource
  · exact Or.inl (List.mem_toFinset.mp hCore)
  · obtain ⟨pair,hPair,hEq⟩ := Finset.mem_image.mp hSource
    obtain ⟨hListed,hParent⟩ := Finset.mem_filter.mp hPair
    exact Or.inr <| List.mem_map.mpr
      ⟨pair, List.mem_filter.mpr ⟨List.mem_toFinset.mp hListed, decide_eq_true hParent⟩, hEq⟩

def thirdGuard (b c p q floor r : ℕ) : Prop :=
  let used := (insert p (availableFactors b c)).filter fun d => d ∣ p + 1 ∨ d ∣ q + 1
  r < seedCutAt 5 floor ∧ (q < r ∧ floor < r ∧ r < 256 * floor + 1 ∧ ¬ excludedFactor c ∣ r + 1 ∧
    ∀ d ∈ used, ¬ d ∣ r + 1) ∧ r < 7 * (floor + 2) + 1

instance (b c p q floor r : ℕ) : Decidable (thirdGuard b c p q floor r) := by
  unfold thirdGuard
  infer_instance

private def fourthGuard (b c p q r floor s : ℕ) : Prop :=
  let used := (insert q (insert p (availableFactors b c))).filter fun d =>
    d ∣ p + 1 ∨ d ∣ q + 1 ∨ d ∣ r + 1
  s < seedCutAt 4 floor ∧ (r < s ∧ floor < s ∧ s < 72 * floor + 1 ∧ ¬ excludedFactor c ∣ s + 1 ∧
    ∀ d ∈ used, ¬ d ∣ s + 1) ∧ s < 6 * (floor + 2) + 1

instance (b c p q r floor s : ℕ) : Decidable (fourthGuard b c p q r floor s) := by
  unfold fourthGuard
  infer_instance

private def fifthGuard (b c p q r s floor t : ℕ) : Prop :=
  let U : Finset ℕ := {p,q,r,s}
  let used := (insert r (insert q (insert p (availableFactors b c)))).filter fun d =>
    ∃ y ∈ U, d ∣ y + 1
  t < seedCutAt 3 floor ∧ (s < t ∧ floor < t ∧ t < 80 * floor + 1 ∧ ¬ excludedFactor c ∣ t + 1 ∧
    ∀ d ∈ used, ¬ d ∣ t + 1) ∧ t < 5 * (floor + 2) + 1

instance (b c p q r s floor t : ℕ) : Decidable (fifthGuard b c p q r s floor t) := by
  unfold fifthGuard
  infer_instance

private def sixthGuard (b c p q r s t floor u : ℕ) : Prop :=
  let U : Finset ℕ := {p,q,r,s,t}
  let used := (insert s (insert r (insert q (insert p (availableFactors b c))))).filter
    fun d => ∃ x ∈ U, d ∣ x + 1
  u < seedCutAt 2 floor ∧
    (t < u ∧ floor < u ∧ u < 4 * (floor + 2) + 1 ∧
      ¬ excludedFactor c ∣ u + 1 ∧ ∀ d ∈ used, ¬ d ∣ u + 1)

instance (b c p q r s t floor u : ℕ) : Decidable (sixthGuard b c p q r s t floor u) := by
  unfold sixthGuard
  infer_instance

theorem third_mem_data {b c p q r : ℕ} (hr : r ∈ nearThirdCandidates b c p q)
    (hCut : r < remainingCountCutoff 7 (nearPrefixProducts b c [p,q]))
    (hSeed : r < seedCutAt 5 (lowerThreshold (nearPrefixProducts b c [p,q]))) :
    r ∈ rawList b c (fun d => d = p ∨ d = q) ∧
      thirdGuard b c p q (lowerThreshold (nearPrefixProducts b c [p,q])) r := by
  unfold nearThirdCandidates at hr
  obtain ⟨hRaw,hGuard⟩ := Finset.mem_filter.mp hr
  exact ⟨raw_list_mem hRaw,hSeed,hGuard,hCut⟩

private theorem fourth_mem_data {b c p q r s : ℕ} (hs : s ∈ nearFourthCandidates b c p q r)
    (hCut : s < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r]))
    (hSeed : s < seedCutAt 4 (lowerThreshold (nearPrefixProducts b c [p,q,r]))) :
    s ∈ rawList b c (fun d => d = p ∨ d = q ∨ d = r) ∧
      fourthGuard b c p q r (lowerThreshold (nearPrefixProducts b c [p,q,r])) s := by
  unfold nearFourthCandidates at hs
  obtain ⟨hRaw,hGuard⟩ := Finset.mem_filter.mp hs
  exact ⟨raw_list_mem hRaw,hSeed,hGuard,hCut⟩

private theorem fifth_mem_data {b c p q r s t : ℕ} (ht : t ∈ nearFifthCandidates b c p q r s)
    (hCut : t < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s]))
    (hSeed : t < seedCutAt 3 (lowerThreshold (nearPrefixProducts b c [p,q,r,s]))) :
    fifthGuard b c p q r s (lowerThreshold (nearPrefixProducts b c [p,q,r,s])) t := by
  unfold nearFifthCandidates at ht
  exact ⟨hSeed,(Finset.mem_filter.mp ht).2,hCut⟩

private theorem sixth_mem_data {b c p q r s t u : ℕ}
    (hu : u ∈ nearExactTenSixthCandidates b c p q r s t)
    (hSeed : u < seedCutAt 2 (lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]))) :
    sixthGuard b c p q r s t (lowerThreshold (nearPrefixProducts b c [p,q,r,s,t])) u := by
  unfold nearExactTenSixthCandidates at hu
  exact ⟨hSeed,(Finset.mem_filter.mp hu).2⟩

private def fourthWindow (b c p q r lo hi : ℕ) : List ℕ :=
  seedCoreWindow b c lo hi ++
    ((nearEightSourceList b c 4).filter fun pair =>
      decide (pair.1 = p ∨ pair.1 = q ∨ pair.1 = r)).map Prod.snd

private theorem fourth_window_of_raw {b c p q r lo hi x : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hx : x ∈ rawList b c (fun d => d = p ∨ d = q ∨ d = r))
    (hLo : lo < x) (hHi : x ≤ hi) : x ∈ fourthWindow b c p q r lo hi := by
  unfold rawList at hx
  rcases List.mem_append.mp hx with hCore | hSource
  · exact List.mem_append_left _ <| mem_seed_core_window hb hc
      (List.mem_append_left _ (List.mem_append_left _ hCore)) hLo hHi
  · exact List.mem_append_right _ hSource

private def fifthWindow (b c p q r s lo hi : ℕ) : List ℕ :=
  seedCoreWindow b c lo hi ++ [p,q,r,s].flatMap fun d => rawGcdSourceWindow 25 8 (22 * 10 ^ 26) d lo hi

private theorem fifth_window_of_mem {b c p q r s lo hi x : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hx : x ∈ nearFifthCandidates b c p q r s)
    (hLo : lo < x) (hHi : x ≤ hi) : x ∈ fifthWindow b c p q r s lo hi := by
  unfold nearFifthCandidates at hx
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hx).1 with hCore | hSource
  · apply List.mem_append_left
    apply mem_seed_core_window hb hc _ hLo hHi
    apply List.mem_append_left
    rcases Finset.mem_union.mp hCore with hLow | hHigh
    · exact List.mem_append_left _ (List.mem_toFinset.mp hLow)
    · exact List.mem_append_right _ (List.mem_toFinset.mp hHigh)
  · apply List.mem_append_right
    obtain ⟨d,hd,hD⟩ := Finset.mem_biUnion.mp hSource
    have hdList : d ∈ [p,q,r,s] := by
      simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hd
    exact List.mem_flatMap.mpr ⟨d,hdList,fifth_source_mem_raw_window hD hLo hHi⟩

private def sixthWindow (b c p q r s t lo hi : ℕ) : List ℕ :=
  seedCoreWindow b c lo hi ++ [p,q,r,s,t].flatMap fun d => rawGcdSourceWindow 29 9 (41 * 10 ^ 27) d lo hi

private theorem sixth_window_of_mem {b c p q r s t lo hi x : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hx : x ∈ nearExactTenSixthCandidates b c p q r s t)
    (hLo : lo < x) (hHi : x ≤ hi) : x ∈ sixthWindow b c p q r s t lo hi := by
  unfold nearExactTenSixthCandidates at hx
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hx).1 with hCore | hSource
  · apply List.mem_append_left
    apply mem_seed_core_window hb hc _ hLo hHi
    unfold nearExactTenSixthCoreCandidates at hCore
    rcases Finset.mem_union.mp hCore with hBelow | hAbove
    · apply List.mem_append_left
      rcases Finset.mem_union.mp hBelow with hLow | hHigh
      · exact List.mem_append_left _ (List.mem_toFinset.mp hLow)
      · exact List.mem_append_right _ (List.mem_toFinset.mp hHigh)
    · exact List.mem_append_right _ (List.mem_toFinset.mp hAbove)
  · apply List.mem_append_right
    obtain ⟨d,hd,hD⟩ := Finset.mem_biUnion.mp hSource
    have hdList : d ∈ [p,q,r,s,t] := by
      simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hd
    exact List.mem_flatMap.mpr ⟨d,hdList,sixth_source_mem_raw_window hD hLo hHi⟩

abbrev SeedSourceTest := ℕ → ℕ → ℕ → Bool

private def endCheck (pure mixed : SeedSourceTest) (b c : ℕ) (R : ℕ × ℕ) (u : ℕ) : Bool :=
  let T := lowerThreshold R
  let H := roundedSeedWindowUpper T
  ((seedSpanTree b c).find T H).isSome && (pure u T H && mixed u T H)

private def sixthCheck (pure mixed : SeedSourceTest) (b c p q r s t : ℕ) (R : ℕ × ℕ) : Bool :=
  let T := lowerThreshold R
  let hi := min (4 * (T + 2) + 1) (seedCutAt 2 T) - 1
  (sixthWindow b c p q r s t (max t T) hi).all fun u =>
    if sixthGuard b c p q r s t T u then endCheck pure mixed b c (extendProducts R u) u else true

private def fifthCheck (pure mixed : SeedSourceTest) (b c p q r s : ℕ) (R : ℕ × ℕ) : Bool :=
  let T := lowerThreshold R
  let hi := min (80 * T + 1) (min (5 * (T + 2) + 1) (seedCutAt 3 T)) - 1
  (fifthWindow b c p q r s (max s T) hi).all fun t =>
    if fifthGuard b c p q r s T t then sixthCheck pure mixed b c p q r s t (extendProducts R t)
    else true

/-- Check every admissible completion of this first-three-prime prefix. -/
def seedHeadCheck (pure mixed : SeedSourceTest) (b c : ℕ) (row : SeedHeadRow) : Bool :=
  let R := nearPrefixProducts b c [row.p,row.q,row.r]
  decide (lowerThreshold R = row.floor) &&
  let lo := max row.r row.floor
  let hi := min (6 * (row.floor + 2) + 1) (seedCutAt 4 row.floor) - 1
  (fourthWindow b c row.p row.q row.r lo hi).all fun s =>
    if fourthGuard b c row.p row.q row.r row.floor s then
      fifthCheck pure mixed b c row.p row.q row.r s (extendProducts R s)
    else true

private theorem sixth_check_of_mem {pure mixed : SeedSourceTest} {b c p q r s t u : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCheck : sixthCheck pure mixed b c p q r s t (nearPrefixProducts b c [p,q,r,s,t]) = true)
    (hu : u ∈ nearExactTenSixthCandidates b c p q r s t)
    (hSeed : u < seedCutAt 2 (lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]))) :
    endCheck pure mixed b c (nearPrefixProducts b c [p,q,r,s,t,u]) u = true := by
  have hGuard := sixth_mem_data hu hSeed
  let T := lowerThreshold (nearPrefixProducts b c [p,q,r,s,t])
  have hLo : max t T < u := max_lt_iff.mpr ⟨hGuard.2.1,hGuard.2.2.1⟩
  have hUpper : u < min (4 * (T + 2) + 1) (seedCutAt 2 T) :=
    lt_min hGuard.2.2.2.1 hGuard.1
  have hList := sixth_window_of_mem hb hc hu hLo (Nat.le_sub_one_of_lt hUpper)
  have hAll := List.all_eq_true.mp hCheck u hList
  rw [if_pos hGuard] at hAll
  exact hAll

private theorem fifth_check_of_mem {pure mixed : SeedSourceTest} {b c p q r s t : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCheck : fifthCheck pure mixed b c p q r s (nearPrefixProducts b c [p,q,r,s]) = true)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hCut : t < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s]))
    (hSeed : t < seedCutAt 3 (lowerThreshold (nearPrefixProducts b c [p,q,r,s]))) :
    sixthCheck pure mixed b c p q r s t (nearPrefixProducts b c [p,q,r,s,t]) = true := by
  have hGuard := fifth_mem_data ht hCut hSeed
  let T := lowerThreshold (nearPrefixProducts b c [p,q,r,s])
  have hLo : max s T < t := max_lt_iff.mpr ⟨hGuard.2.1.1,hGuard.2.1.2.1⟩
  have hUpper : t < min (80 * T + 1) (min (5 * (T + 2) + 1) (seedCutAt 3 T)) :=
    lt_min hGuard.2.1.2.2.1 (lt_min hGuard.2.2 hGuard.1)
  have hList := fifth_window_of_mem hb hc ht hLo (Nat.le_sub_one_of_lt hUpper)
  have hAll := List.all_eq_true.mp hCheck t hList
  rw [if_pos hGuard] at hAll
  exact hAll

/-- The symbolic traversal links any qualifying sextuple to its checked span and its two source tests. -/
theorem seed_windows_from_head {pure mixed : SeedSourceTest} {checkSpan : SeedWindowSpan → Bool}
    {b c p q r s t u : ℕ} {row : SeedHeadRow}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hRow : row.p = p ∧ row.q = q ∧ row.r = r)
    (hHeadCheck : seedHeadCheck pure mixed b c row = true)
    (hSpanCheck : (seedSpanTree b c).all checkSpan = true)
    (hs : s ∈ nearFourthCandidates b c p q r) (ht : t ∈ nearFifthCandidates b c p q r s)
    (hu : u ∈ nearExactTenSixthCandidates b c p q r s t)
    (hsCut : s < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r]))
    (htCut : t < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s]))
    (hsSeed : s < seedCutAt 4 (lowerThreshold (nearPrefixProducts b c [p,q,r])))
    (htSeed : t < seedCutAt 3 (lowerThreshold (nearPrefixProducts b c [p,q,r,s])))
    (huSeed : u < seedCutAt 2 (lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]))) :
    let T := lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u])
    let H := roundedSeedWindowUpper T
    ∃ span, span.lo ≤ T ∧ H ≤ span.hi ∧ checkSpan span = true ∧
      pure u T H = true ∧ mixed u T H = true := by
  obtain ⟨hP,hQ,hR⟩ := hRow
  unfold seedHeadCheck at hHeadCheck
  simp only [hP,hQ,hR,Bool.and_eq_true] at hHeadCheck
  have hFloor := of_decide_eq_true hHeadCheck.1
  obtain ⟨hList,hGuard⟩ := fourth_mem_data hs hsCut hsSeed
  rw [hFloor] at hGuard
  have hLo : max r row.floor < s := max_lt_iff.mpr ⟨hGuard.2.1.1,hGuard.2.1.2.1⟩
  have hHi : s < min (6 * (row.floor + 2) + 1) (seedCutAt 4 row.floor) :=
    lt_min hGuard.2.2 hGuard.1
  have hWindow := fourth_window_of_raw hb hc hList hLo (Nat.le_sub_one_of_lt hHi)
  have hAll := List.all_eq_true.mp hHeadCheck.2 s hWindow
  rw [if_pos hGuard] at hAll
  have hFifth : fifthCheck pure mixed b c p q r s (nearPrefixProducts b c [p,q,r,s]) = true := hAll
  have hSixth := fifth_check_of_mem hb hc hFifth ht htCut htSeed
  have hEnd := sixth_check_of_mem hb hc hSixth hu huSeed
  unfold endCheck at hEnd
  dsimp only at hEnd
  obtain ⟨hSome,hPure,hMixed⟩ := by simpa only [Bool.and_eq_true] using hEnd
  let T := lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u])
  let H := roundedSeedWindowUpper T
  change (((seedSpanTree b c).find T H).isSome = true) at hSome
  cases hFind : (seedSpanTree b c).find T H with
  | none => simp [hFind] at hSome
  | some span =>
    obtain ⟨hLo,hHi,hSpan⟩ := SeedSpanTree.find_checked hSpanCheck hFind
    exact ⟨span,hLo,hHi,hSpan,hPure,hMixed⟩

#print axioms seed_windows_from_head

end OMA.Erdos1052Z11NearExactTenSeedTraversal
