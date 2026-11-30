import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSquareEarlyTraversal

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidateList nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (rawList raw_list_mem)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthTable)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors excludedFactor)
open OMA.Erdos1052Z11NearSecondData (closeSecondLimit)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

open private secondRaw second_mem_raw from Erdos1052Z11NearExactTenSeedHeadCoverage
open private first_five_covered from Erdos1052Z11ExcludeNearExactTen
open private fourthWindow fourth_window_of_raw from Erdos1052Z11NearExactTenSeedTraversalSupport
open private fourthSupport fifthSupport sixthSupport rangeFilter mem_range_filter
  fifthWindow mem_fifth_window sixthWindow mem_sixth_window
  from Erdos1052Z11NearExactTwelveEighthSuffixCoverage

def squareFirstChoices (b c : ℕ) : List ℕ :=
  (nearMinimumCandidateList b c).filter fun p =>
    decide (p < remainingCountCutoff 11 (nearPrefixProducts b c []))

def squareSecondChoices (b c p : ℕ) : List ℕ :=
  let R := nearPrefixProducts b c [p]
  let used := (availableFactors b c).filter fun d => d ∣ p + 1
  (secondRaw b c p).filter fun q => decide (q < remainingCountCutoff 10 R ∧
    p < q ∧ lowerThreshold R < q ∧ q < closeSecondLimit b c p ∧ ¬ excludedFactor c ∣ q + 1 ∧
    ∀ d ∈ used, ¬ d ∣ q + 1)

def squareThirdChoices (b c p q : ℕ) : List ℕ :=
  let R := nearPrefixProducts b c [p,q]
  let T := lowerThreshold R
  let used := (insert p (availableFactors b c)).filter fun d => d ∣ p + 1 ∨ d ∣ q + 1
  (rawList b c (fun d => d = p ∨ d = q)).filter fun r => decide (r < remainingCountCutoff 9 R ∧
    q < r ∧ T < r ∧ r < 256 * T + 1 ∧ ¬ excludedFactor c ∣ r + 1 ∧
    ∀ d ∈ used, ¬ d ∣ r + 1)

/-- The first three ordered exterior choices under the fourteen-exterior count bounds. -/
def squareHeads (b c : ℕ) : List (ℕ × ℕ × ℕ) :=
  (squareFirstChoices b c).flatMap fun p =>
    (squareSecondChoices b c p).flatMap fun q =>
      (squareThirdChoices b c p q).map fun r => (p,q,r)

theorem squareHead_mem {b c p q r : ℕ}
    (hp : p ∈ nearMinimumCandidates b c)
    (hq : q ∈ nearSecondCandidates b c p) (hr : r ∈ nearThirdCandidates b c p q)
    (hpCut : p < remainingCountCutoff 11 (nearPrefixProducts b c []))
    (hqCut : q < remainingCountCutoff 10 (nearPrefixProducts b c [p]))
    (hrCut : r < remainingCountCutoff 9 (nearPrefixProducts b c [p,q])) :
    (p,q,r) ∈ squareHeads b c := by
  have hpIn : p ∈ squareFirstChoices b c :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hp,decide_eq_true hpCut⟩
  have hqIn : q ∈ squareSecondChoices b c p :=
    List.mem_filter.mpr ⟨second_mem_raw hq,decide_eq_true ⟨hqCut,(Finset.mem_filter.mp hq).2⟩⟩
  have hrIn : r ∈ squareThirdChoices b c p q :=
    List.mem_filter.mpr ⟨raw_list_mem (Finset.mem_filter.mp hr).1,
      decide_eq_true ⟨hrCut,(Finset.mem_filter.mp hr).2⟩⟩
  exact List.mem_flatMap.mpr ⟨p,hpIn,List.mem_flatMap.mpr ⟨q,hqIn,List.mem_map.mpr ⟨r,hrIn,rfl⟩⟩⟩

def squareFourthChoices (b c p q r : ℕ) (R : ℕ × ℕ) : List ℕ :=
  let T := lowerThreshold R
  let lo := max r T
  let hi := min (72 * T) (remainingCountCutoff 8 R - 1)
  (rangeFilter lo hi (fourthWindow b c p q r lo hi)).filter fun s =>
    decide (fourthSupport b c p q r s)

def squareFifthChoices (b c p q r s : ℕ) (R : ℕ × ℕ) : List ℕ :=
  let T := lowerThreshold R
  let lo := max s T
  let hi := min (80 * T) (remainingCountCutoff 7 R - 1)
  (fifthWindow b c p q r s lo hi).filter fun t => decide (fifthSupport b c p q r s t)

def squareSixthChoices (b c p q r s t : ℕ) (R : ℕ × ℕ) : List ℕ :=
  let lo := max t (lowerThreshold R)
  let hi := min (481 * 10 ^ 26 - 1) (remainingCountCutoff 6 R - 1)
  (sixthWindow b c p q r s t lo hi).filter fun u => decide (sixthSupport b c p q r s t u)

theorem squareFourth_mem {b c p q r s : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hs : s ∈ nearFourthCandidates b c p q r)
    (hsCut : s < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r])) :
    s ∈ squareFourthChoices b c p q r (nearPrefixProducts b c [p,q,r]) := by
  obtain ⟨hRaw,hData⟩ := Finset.mem_filter.mp hs
  have hLo := max_lt_iff.mpr ⟨hData.1,hData.2.1⟩
  have hUp := le_min (Nat.le_of_lt_succ hData.2.2.1) (Nat.le_sub_one_of_lt hsCut)
  have hWin := fourth_window_of_raw hb hc (raw_list_mem hRaw) hLo hUp
  exact List.mem_filter.mpr ⟨mem_range_filter hWin hLo hUp,decide_eq_true hData.2.2.2⟩

theorem squareFifth_mem {b c p q r s t : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (htCut : t < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r,s])) :
    t ∈ squareFifthChoices b c p q r s (nearPrefixProducts b c [p,q,r,s]) := by
  have hBase (d : ℕ) (hd : d ∈ ({p,q,r,s} : Finset ℕ)) : d ∈ beforeSixthTable b c := by
    apply first_five_covered hb hc hp hq hr hs ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
    tauto
  have hData := (Finset.mem_filter.mp ht).2
  have hLo := max_lt_iff.mpr ⟨hData.1,hData.2.1⟩
  have hUp := le_min (Nat.le_of_lt_succ hData.2.2.1) (Nat.le_sub_one_of_lt htCut)
  exact List.mem_filter.mpr ⟨mem_fifth_window hb hc hBase ht hLo hUp,
    decide_eq_true hData.2.2.2⟩

theorem squareSixth_mem {b c p q r s t u : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hu : u ∈ nearExactTwelveSixthCandidates b c p q r s t) (huHi : u < 481 * 10 ^ 26) :
    u ∈ squareSixthChoices b c p q r s t (nearPrefixProducts b c [p,q,r,s,t]) := by
  have hBase (d : ℕ) (hd : d ∈ ({p,q,r,s,t} : Finset ℕ)) : d ∈ beforeSixthTable b c :=
    first_five_covered hb hc hp hq hr hs ht hd
  have hData := (Finset.mem_filter.mp hu).2
  have hLo := max_lt_iff.mpr ⟨hData.1,hData.2.1⟩
  have hUp := le_min (Nat.le_sub_one_of_lt huHi) (Nat.le_sub_one_of_lt hData.2.2.1)
  exact List.mem_filter.mpr ⟨mem_sixth_window hb hc hBase hu hLo hUp,
    decide_eq_true hData.2.2.2⟩

end OMA.Erdos1052Z11NearSquareEarlyTraversal
