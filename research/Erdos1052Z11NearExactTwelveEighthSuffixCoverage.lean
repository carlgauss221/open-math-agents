import Erdos1052Z11NearExactTwelveEighthHeadCoverage
import Erdos1052Z11NearExactTwelveEighthWindowData
import Erdos1052Z11NearExactTwelveEighthSourceCache
import Erdos1052Z11ExcludeNearExactTen

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSeedTraversal
  (SeedHeadRow seedCoreWindow mem_seed_core_window raw_list_mem)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases (nearExactTenSixthCoreCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCoreCandidates (nearExactTwelveSixthHighCoreCandidates)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthTable)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors excludedFactor)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSeventhThresholds (scaledCritical)
open OMA.Erdos1052Z11NearFourthThresholds (criticalLower)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private first_five_covered from Erdos1052Z11ExcludeNearExactTen
open private fourthWindow fourth_window_of_raw from Erdos1052Z11NearExactTenSeedTraversalSupport
open private highCoreList from Erdos1052Z11NearExactTwelveSixthCoreCandidates

private def stageUpper (count scale : ℕ) (R : ℕ × ℕ) : ℕ :=
  min (remainingCountCutoff count R - 1) (scaledCritical R eighthMaximum scale)

private theorem le_stage_upper {count scale x : ℕ} {R : ℕ × ℕ}
    (hx : eighthAdmitted count scale R x) : x ≤ stageUpper count scale R :=
  le_min (Nat.le_sub_one_of_lt hx.1) hx.2

private def fourthSupport (b c p q r s : ℕ) : Prop :=
  let used := (insert q (insert p (availableFactors b c))).filter fun d =>
    d ∣ p + 1 ∨ d ∣ q + 1 ∨ d ∣ r + 1
  ¬ excludedFactor c ∣ s + 1 ∧ ∀ d ∈ used, ¬ d ∣ s + 1

instance (b c p q r s : ℕ) : Decidable (fourthSupport b c p q r s) := by
  unfold fourthSupport
  infer_instance

private def fifthSupport (b c p q r s t : ℕ) : Prop :=
  let U : Finset ℕ := {p,q,r,s}
  let used := (insert r (insert q (insert p (availableFactors b c)))).filter fun d =>
    ∃ y ∈ U, d ∣ y + 1
  ¬ excludedFactor c ∣ t + 1 ∧ ∀ d ∈ used, ¬ d ∣ t + 1

instance (b c p q r s t : ℕ) : Decidable (fifthSupport b c p q r s t) := by
  unfold fifthSupport
  infer_instance

private def sixthSupport (b c p q r s t u : ℕ) : Prop :=
  let U : Finset ℕ := {p,q,r,s,t}
  let used := (insert s (insert r (insert q (insert p (availableFactors b c))))).filter
    fun d => ∃ x ∈ U, d ∣ x + 1
  ¬ excludedFactor c ∣ u + 1 ∧ ∀ d ∈ used, ¬ d ∣ u + 1

instance (b c p q r s t u : ℕ) : Decidable (sixthSupport b c p q r s t u) := by
  unfold sixthSupport
  infer_instance

private def rangeFilter (lo hi : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter fun x => decide (lo < x ∧ x ≤ hi)

private theorem mem_range_filter {xs : List ℕ} {lo hi x : ℕ}
    (hx : x ∈ xs) (hLo : lo < x) (hHi : x ≤ hi) : x ∈ rangeFilter lo hi xs :=
  List.mem_filter.mpr ⟨hx,decide_eq_true ⟨hLo,hHi⟩⟩

private def fifthWindow (b c p q r s lo hi : ℕ) : List ℕ :=
  seedCoreWindow b c lo hi ++
    rangeFilter lo hi ([p,q,r,s].flatMap cachedFifthSources)

private theorem mem_fifth_window {b c p q r s t lo hi : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hBase : ∀ d ∈ ({p,q,r,s} : Finset ℕ), d ∈ beforeSixthTable b c)
    (ht : t ∈ nearFifthCandidates b c p q r s) (hLo : lo < t) (hHi : t ≤ hi) :
    t ∈ fifthWindow b c p q r s lo hi := by
  unfold nearFifthCandidates at ht
  rcases Finset.mem_union.mp (Finset.mem_filter.mp ht).1 with hCore | hSource
  · apply List.mem_append_left
    apply mem_seed_core_window hb hc _ hLo hHi
    apply List.mem_append_left
    rcases Finset.mem_union.mp hCore with hLow | hHigh
    · exact List.mem_append_left _ (List.mem_toFinset.mp hLow)
    · exact List.mem_append_right _ (List.mem_toFinset.mp hHigh)
  · apply List.mem_append_right
    apply mem_range_filter _ hLo hHi
    obtain ⟨d,hd,htd⟩ := Finset.mem_biUnion.mp hSource
    have hdList : d ∈ [p,q,r,s] := by
      simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hd
    exact List.mem_flatMap.mpr ⟨d,hdList,(eighth_source_cache_covers hb hc (hBase d hd)).1 _ htd⟩

private def sixthWindow (b c p q r s t lo hi : ℕ) : List ℕ :=
  seedCoreWindow b c lo hi ++ rangeFilter lo hi
    (highCoreList b c ++ [p,q,r,s,t].flatMap cachedSixthSources)

private theorem mem_sixth_window {b c p q r s t u lo hi : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hBase : ∀ d ∈ ({p,q,r,s,t} : Finset ℕ), d ∈ beforeSixthTable b c)
    (hu : u ∈ nearExactTwelveSixthCandidates b c p q r s t) (hLo : lo < u) (hHi : u ≤ hi) :
    u ∈ sixthWindow b c p q r s t lo hi := by
  unfold nearExactTwelveSixthCandidates at hu
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hu).1 with hCore | hSource
  · rcases Finset.mem_union.mp hCore with hOld | hNew
    · apply List.mem_append_left
      apply mem_seed_core_window hb hc _ hLo hHi
      unfold nearExactTenSixthCoreCandidates at hOld
      rcases Finset.mem_union.mp hOld with hBelow | hAbove
      · apply List.mem_append_left
        rcases Finset.mem_union.mp hBelow with hLow | hHigh
        · exact List.mem_append_left _ (List.mem_toFinset.mp hLow)
        · exact List.mem_append_right _ (List.mem_toFinset.mp hHigh)
      · exact List.mem_append_right _ (List.mem_toFinset.mp hAbove)
    · exact List.mem_append_right _ <| mem_range_filter
        (List.mem_append_left _ (List.mem_toFinset.mp hNew)) hLo hHi
  · apply List.mem_append_right
    apply mem_range_filter _ hLo hHi
    apply List.mem_append_right
    obtain ⟨d,hd,hud⟩ := Finset.mem_biUnion.mp hSource
    have hdList : d ∈ [p,q,r,s,t] := by
      simpa only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hd
    exact List.mem_flatMap.mpr ⟨d,hdList,(eighth_source_cache_covers hb hc (hBase d hd)).2 _ hud⟩

private def matchingBlock (b c p q r : ℕ) : Option EighthWindowBlock :=
  (eighthWindowBlocks b c).find? fun block => decide (block.p = p ∧ block.q = q ∧ block.r = r)

private def tailsAtHead (b c p q r : ℕ) : List EighthWindowTail :=
  ((matchingBlock b c p q r).map EighthWindowBlock.tails).getD []

private def checkSixth (b c p q r s t : ℕ) (R : ℕ × ℕ) (rows : List EighthWindowTail) : Bool :=
  let lo := max t (lowerThreshold R)
  let hi := stageUpper 6 2 R
  let stored := rows.filter fun row => decide (row.t = t)
  (sixthWindow b c p q r s t lo hi).all fun u =>
    if sixthSupport b c p q r s t u then
      let S := extendProducts R u
      let lo' := max u (lowerThreshold S)
      let hi' := criticalLower S eighthMaximum
      if lo' < hi' then
        stored.any fun row => decide (row.u = u ∧ row.lo = lo' ∧ row.hi = hi')
      else true
    else true

private def checkFifth (b c p q r s : ℕ) (R : ℕ × ℕ) (rows : List EighthWindowTail) : Bool :=
  let T := lowerThreshold R
  let lo := max s T
  let hi := min (80 * T) (stageUpper 7 3 R)
  let stored := rows.filter fun row => decide (row.s = s)
  (fifthWindow b c p q r s lo hi).all fun t =>
    if fifthSupport b c p q r s t then checkSixth b c p q r s t (extendProducts R t) stored
    else true

/-- The possible fourth choices, restricted by their critical and count cutoffs. -/
def eighthFourthChoices (b c : ℕ) (head : SeedHeadRow) : List ℕ :=
  let R := nearPrefixProducts b c [head.p,head.q,head.r]
  let T := lowerThreshold R
  let lo := max head.r T
  let hi := min (72 * T) (stageUpper 8 4 R)
  rangeFilter lo hi (fourthWindow b c head.p head.q head.r lo hi)

def eighthFourthCheck (b c : ℕ) (head : SeedHeadRow) (s : ℕ) : Bool :=
  if fourthSupport b c head.p head.q head.r s then
    checkFifth b c head.p head.q head.r s (nearPrefixProducts b c [head.p,head.q,head.r,s])
      (tailsAtHead b c head.p head.q head.r)
  else true

/-- Check coverage of every critical suffix of an earlier verified head. -/
def eighthHeadCheck (b c : ℕ) (head : SeedHeadRow) : Bool :=
  (eighthFourthChoices b c head).all (eighthFourthCheck b c head)

private theorem checked_sixth_mem {b c p q r s t u : ℕ} {rows : List EighthWindowTail}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hBase : ∀ d ∈ ({p,q,r,s,t} : Finset ℕ), d ∈ beforeSixthTable b c)
    (hCheck : checkSixth b c p q r s t (nearPrefixProducts b c [p,q,r,s,t]) rows = true)
    (hu : u ∈ nearExactTwelveSixthCandidates b c p q r s t)
    (huCrit : u ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s,t]) eighthMaximum 2)
    (hWindow : max u (lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u])) <
      criticalLower (nearPrefixProducts b c [p,q,r,s,t,u]) eighthMaximum) :
    ∃ tail ∈ rows, tail.t = t ∧ tail.u = u ∧
      tail.lo = max u (lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u])) ∧
      tail.hi = criticalLower (nearPrefixProducts b c [p,q,r,s,t,u]) eighthMaximum := by
  have hData := (Finset.mem_filter.mp hu).2
  have hLo := max_lt_iff.mpr ⟨hData.1,hData.2.1⟩
  have hHi := le_stage_upper (count := 6) (scale := 2) ⟨hData.2.2.1,huCrit⟩
  have hL := mem_sixth_window hb hc hBase hu hLo hHi
  have hTest : sixthSupport b c p q r s t u := hData.2.2.2
  have hAll := List.all_eq_true.mp hCheck u hL
  rw [if_pos hTest] at hAll
  dsimp only at hAll
  change max u (lowerThreshold (extendProducts (nearPrefixProducts b c [p,q,r,s,t]) u)) <
    criticalLower (extendProducts (nearPrefixProducts b c [p,q,r,s,t]) u) eighthMaximum at hWindow
  rw [if_pos hWindow] at hAll
  obtain ⟨tail,hTail,hFields⟩ := List.any_eq_true.mp hAll
  obtain ⟨hTailRow,hT⟩ := List.mem_filter.mp hTail
  obtain ⟨hU,hFloor,hCritical⟩ := of_decide_eq_true hFields
  exact ⟨tail,hTailRow,of_decide_eq_true hT,hU,hFloor,hCritical⟩

private theorem checked_fifth_mem {b c p q r s t u : ℕ} {rows : List EighthWindowTail}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hBase : ∀ d ∈ ({p,q,r,s,t} : Finset ℕ), d ∈ beforeSixthTable b c)
    (hCheck : checkFifth b c p q r s (nearPrefixProducts b c [p,q,r,s]) rows = true)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hu : u ∈ nearExactTwelveSixthCandidates b c p q r s t)
    (htAdmitted : eighthAdmitted 7 3 (nearPrefixProducts b c [p,q,r,s]) t)
    (huCrit : u ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s,t]) eighthMaximum 2)
    (hWindow : max u (lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u])) <
      criticalLower (nearPrefixProducts b c [p,q,r,s,t,u]) eighthMaximum) :
    ∃ tail ∈ rows, tail.s = s ∧ tail.t = t ∧ tail.u = u ∧
      tail.lo = max u (lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u])) ∧
      tail.hi = criticalLower (nearPrefixProducts b c [p,q,r,s,t,u]) eighthMaximum := by
  have hData := (Finset.mem_filter.mp ht).2
  have hLo := max_lt_iff.mpr ⟨hData.1,hData.2.1⟩
  have hHi := le_min (Nat.le_of_lt_succ hData.2.2.1) (le_stage_upper htAdmitted)
  have hBase' : ∀ d ∈ ({p,q,r,s} : Finset ℕ), d ∈ beforeSixthTable b c := by
    intro d hd
    apply hBase
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd ⊢
    aesop
  have hL := mem_fifth_window hb hc hBase' ht hLo hHi
  have hTest : fifthSupport b c p q r s t := hData.2.2.2
  have hAll := List.all_eq_true.mp hCheck t hL
  rw [if_pos hTest] at hAll
  obtain ⟨tail,hTail,hFields⟩ := checked_sixth_mem hb hc hBase hAll hu huCrit hWindow
  obtain ⟨hTailRow,hS⟩ := List.mem_filter.mp hTail
  exact ⟨tail,hTailRow,of_decide_eq_true hS,hFields⟩

/-- The verified suffix check provides the complete window record for this prefix. -/
theorem eighth_window_of_head_check {b c p q r s t u : ℕ} {head : SeedHeadRow}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hHead : head.p = p ∧ head.q = q ∧ head.r = r)
    (hCheck : eighthHeadCheck b c head = true)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hu : u ∈ nearExactTwelveSixthCandidates b c p q r s t)
    (hsAdmitted : eighthAdmitted 8 4 (nearPrefixProducts b c [p,q,r]) s)
    (htAdmitted : eighthAdmitted 7 3 (nearPrefixProducts b c [p,q,r,s]) t)
    (huCrit : u ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s,t]) eighthMaximum 2)
    (hWindow : max u (lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u])) <
      criticalLower (nearPrefixProducts b c [p,q,r,s,t,u]) eighthMaximum) :
    ∃ block ∈ eighthWindowBlocks b c, block.p = p ∧ block.q = q ∧ block.r = r ∧
      ∃ row ∈ block.tails, row.s = s ∧ row.t = t ∧ row.u = u ∧
        row.lo = max u (lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u])) ∧
        row.hi = criticalLower (nearPrefixProducts b c [p,q,r,s,t,u]) eighthMaximum := by
  obtain ⟨hP,hQ,hR⟩ := hHead
  unfold eighthHeadCheck eighthFourthChoices eighthFourthCheck at hCheck
  simp only [hP,hQ,hR] at hCheck
  obtain ⟨hRaw,hData⟩ := Finset.mem_filter.mp hs
  have hLo := max_lt_iff.mpr ⟨hData.1,hData.2.1⟩
  have hHi := le_min (Nat.le_of_lt_succ hData.2.2.1) (le_stage_upper hsAdmitted)
  have hList := mem_range_filter
    (fourth_window_of_raw hb hc (raw_list_mem hRaw) hLo hHi) hLo hHi
  have hTest : fourthSupport b c p q r s := hData.2.2.2
  have hAll := List.all_eq_true.mp hCheck s hList
  rw [if_pos hTest] at hAll
  obtain ⟨tail,hTail,hFields⟩ := checked_fifth_mem hb hc
    (fun _ hd => first_five_covered hb hc hp hq hr hs ht hd) hAll ht hu htAdmitted huCrit hWindow
  unfold tailsAtHead at hTail
  cases hFound : matchingBlock b c p q r with
  | none => simp [hFound] at hTail
  | some block =>
    have hTailIn : tail ∈ block.tails := by simpa only [hFound,Option.map_some,Option.getD_some] using hTail
    unfold matchingBlock at hFound
    have hBlockFields := List.find?_some
      (p := fun row : EighthWindowBlock => decide (row.p = p ∧ row.q = q ∧ row.r = r)) hFound
    obtain ⟨hBP,hBQ,hBR⟩ := of_decide_eq_true hBlockFields
    exact ⟨block,List.mem_of_find?_eq_some hFound,hBP,hBQ,hBR,tail,hTailIn,hFields⟩

#print axioms eighth_window_of_head_check

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
