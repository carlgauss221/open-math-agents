import Erdos1052Z11NearExactTwelveEighthCriticalSeventh
import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog (WTree)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (beforeEighthTable before_eighth_of_catalogs)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (raw_list_mem)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases (nearExactTwelveSeventhCandidates)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthTable)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSeventhThresholds (scaledCritical)
open OMA.Erdos1052Z11NearFourthThresholds (criticalLower)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private first_five_covered from Erdos1052Z11ExcludeNearExactTen
open private fourthWindow fourth_window_of_raw from Erdos1052Z11NearExactTenSeedTraversalSupport
open private fourthSupport fifthSupport sixthSupport rangeFilter mem_range_filter
  fifthWindow mem_fifth_window sixthWindow mem_sixth_window
  from Erdos1052Z11NearExactTwelveEighthSuffixCoverage

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def criticalFourthChoices (b c p q r : ℕ) (R : ℕ × ℕ) : List ℕ :=
  let T := lowerThreshold R
  let lo := max r T
  let hi := min (72 * T) (stageCut 8 5 R)
  (rangeFilter lo hi (fourthWindow b c p q r lo hi)).filter fun s =>
    decide (fourthSupport b c p q r s)

def criticalFifthChoices (b c p q r s : ℕ) (R : ℕ × ℕ) : List ℕ :=
  let T := lowerThreshold R
  let lo := max s T
  let hi := min (80 * T) (stageCut 7 4 R)
  (fifthWindow b c p q r s lo hi).filter fun t => decide (fifthSupport b c p q r s t)

def criticalSixthChoices (b c p q r s t : ℕ) (R : ℕ × ℕ) : List ℕ :=
  let lo := max t (lowerThreshold R)
  let hi := stageCut 6 3 R
  (sixthWindow b c p q r s t lo hi).filter fun u => decide (sixthSupport b c p q r s t u)

def criticalAfterSixth (b c : ℕ) (prior : List ℕ) (u : ℕ) (R6 : ℕ × ℕ) : Bool :=
  if lowerThreshold R6 ≤ 17 * 10 ^ 28 then
    (criticalSeventhChoices b c u prior R6).all (seventhLeafCheck (WTree b c) R6)
  else true

def criticalAtFifth (b c p q r s t : ℕ) (R5 : ℕ × ℕ) : Bool :=
  (criticalSixthChoices b c p q r s t R5).all fun u =>
    criticalAfterSixth b c [p,q,r,s,t,u] u (extendProducts R5 u)

def criticalAtFourth (b c p q r s : ℕ) (R4 : ℕ × ℕ) : Bool :=
  (criticalFifthChoices b c p q r s R4).all fun t =>
    criticalAtFifth b c p q r s t (extendProducts R4 t)

/-- Check the suffixes of a fixed head by intersecting the two sorted catalogs
with each numeric window. No list of eighth windows is stored. -/
def criticalHeadCheck (b c : ℕ) (head : ℕ × ℕ × ℕ) : Bool :=
  let (p,q,r) := head
  let R3 := nearPrefixProducts b c [p,q,r]
  (criticalFourthChoices b c p q r R3).all fun s =>
    criticalAtFourth b c p q r s (extendProducts R3 s)

def criticalProfileCheck (b c : ℕ) : Bool :=
  (criticalHeads b c).all (criticalHeadCheck b c)

private theorem critical_fourth_mem {b c p q r s : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hs : s ∈ nearFourthCandidates b c p q r)
    (hHi : s ≤ stageCut 8 5 (nearPrefixProducts b c [p,q,r])) :
    s ∈ criticalFourthChoices b c p q r (nearPrefixProducts b c [p,q,r]) := by
  obtain ⟨hRaw,hData⟩ := Finset.mem_filter.mp hs
  have hLo := max_lt_iff.mpr ⟨hData.1,hData.2.1⟩
  have hUp := le_min (Nat.le_of_lt_succ hData.2.2.1) hHi
  have hWin := fourth_window_of_raw hb hc (raw_list_mem hRaw) hLo hUp
  exact List.mem_filter.mpr ⟨mem_range_filter hWin hLo hUp,decide_eq_true hData.2.2.2⟩

private theorem critical_fifth_mem {b c p q r s t : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hBase : ∀ d ∈ ({p,q,r,s} : Finset ℕ), d ∈ beforeSixthTable b c)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hHi : t ≤ stageCut 7 4 (nearPrefixProducts b c [p,q,r,s])) :
    t ∈ criticalFifthChoices b c p q r s (nearPrefixProducts b c [p,q,r,s]) := by
  have hData := (Finset.mem_filter.mp ht).2
  have hLo := max_lt_iff.mpr ⟨hData.1,hData.2.1⟩
  have hUp := le_min (Nat.le_of_lt_succ hData.2.2.1) hHi
  exact List.mem_filter.mpr ⟨mem_fifth_window hb hc hBase ht hLo hUp,
    decide_eq_true hData.2.2.2⟩

private theorem critical_sixth_mem {b c p q r s t u : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hBase : ∀ d ∈ ({p,q,r,s,t} : Finset ℕ), d ∈ beforeSixthTable b c)
    (hu : u ∈ nearExactTwelveSixthCandidates b c p q r s t)
    (huCrit : u ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s,t]) criticalK 3) :
    u ∈ criticalSixthChoices b c p q r s t (nearPrefixProducts b c [p,q,r,s,t]) := by
  have hData := (Finset.mem_filter.mp hu).2
  have hLo := max_lt_iff.mpr ⟨hData.1,hData.2.1⟩
  have hHi := le_stage_cut hData.2.2.1 huCrit
  exact List.mem_filter.mpr ⟨mem_sixth_window hb hc hBase hu hLo hHi,
    decide_eq_true hData.2.2.2⟩

/-- Turn a verified profile traversal into the critical-window exclusion. -/
theorem critical_eighth_window_of_checks {b c p q r s t u v w a z : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hWValid : (WTree b c).valid a z = true) (hCheck : criticalProfileCheck b c = true)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hu : u ∈ nearExactTwelveSixthCandidates b c p q r s t)
    (hv : v ∈ nearExactTwelveSeventhCandidates b c p q r s t u)
    (hCounts : p < remainingCountCutoff 11 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 10 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 9 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r,s]))
    (hT6 : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) ≤ 17 * 10 ^ 28)
    (hT7 : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) ≤ 5 * 10 ^ 30)
    (hLo : max v (lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v])) < w)
    (hCap : w < 201 * 10 ^ 29)
    (hWCount : w < remainingCountCutoff 4 (nearPrefixProducts b c [p,q,r,s,t,u,v]))
    (hW : w ∈ (WTree b c).toList)
    (hScales : p ≤ scaledCritical (nearPrefixProducts b c []) criticalK 8 ∧
      q ≤ scaledCritical (nearPrefixProducts b c [p]) criticalK 7 ∧
      r ≤ scaledCritical (nearPrefixProducts b c [p,q]) criticalK 6 ∧
      s ≤ scaledCritical (nearPrefixProducts b c [p,q,r]) criticalK 5 ∧
      t ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s]) criticalK 4 ∧
      u ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s,t]) criticalK 3 ∧
      v ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s,t,u]) criticalK 2) :
    criticalLower (nearPrefixProducts b c [p,q,r,s,t,u,v]) criticalK < w := by
  obtain ⟨hpCount,hqCount,hrCount,hsCount,htCount⟩ := hCounts
  obtain ⟨hpS,hqS,hrS,hsS,htS,huS,hvS⟩ := hScales
  have hHead := critical_head_mem hp hq hr (le_stage_cut hpCount hpS) (le_stage_cut hqCount hqS)
    (le_stage_cut hrCount hrS)
  have hHeadCheck := List.all_eq_true.mp hCheck _ hHead
  have hsIn := critical_fourth_mem hb hc hs (le_stage_cut hsCount hsS)
  have hsCheck := List.all_eq_true.mp hHeadCheck s hsIn
  have hFiveBase (d : ℕ) (hd : d ∈ ({p,q,r,s,t} : Finset ℕ)) : d ∈ beforeSixthTable b c :=
    first_five_covered hb hc hp hq hr hs ht hd
  have hFourBase (d : ℕ) (hd : d ∈ ({p,q,r,s} : Finset ℕ)) : d ∈ beforeSixthTable b c := by
    apply hFiveBase
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd ⊢
    tauto
  have htIn := critical_fifth_mem hb hc hFourBase ht (le_stage_cut htCount htS)
  have htCheck := List.all_eq_true.mp hsCheck t htIn
  have huIn := critical_sixth_mem hb hc hFiveBase hu huS
  have huCheck := List.all_eq_true.mp htCheck u huIn
  have hvTable : v ∈ beforeEighthTable b c :=
    before_eighth_of_catalogs hb hc hp hq hr hs ht hu hv (by simp)
  have hvIn := critical_seventh_mem hb hc hv hvTable hvS
  have hVAll : (criticalSeventhChoices b c u [p,q,r,s,t,u] (nearPrefixProducts b c [p,q,r,s,t,u])).all
      (seventhLeafCheck (WTree b c) (nearPrefixProducts b c [p,q,r,s,t,u])) = true := by
    change criticalAfterSixth b c [p,q,r,s,t,u] u (nearPrefixProducts b c [p,q,r,s,t,u]) = true at huCheck
    simpa only [criticalAfterSixth,if_pos hT6] using huCheck
  exact seventh_leaf_excludes hWValid (List.all_eq_true.mp hVAll v hvIn) hT7 hW hLo hCap hWCount

end OMA.Erdos1052Z11NearExactTwelveEighthCritical
