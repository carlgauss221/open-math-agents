import Erdos1052Z11NearExactTwelveEighthHeadCoverage
import Erdos1052Z11NearExactTwelveBeforeEighthData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical

open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidateList nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (rawList raw_list_mem)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSeventhThresholds (scaledCritical)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors excludedFactor)
open OMA.Erdos1052Z11NearSecondData (closeSecondLimit)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private secondRaw second_mem_raw from Erdos1052Z11NearExactTenSeedHeadCoverage

def criticalK : ℕ := 10 ^ 37

def stageCut (count scale : ℕ) (R : ℕ × ℕ) : ℕ :=
  min (remainingCountCutoff count R - 1) (scaledCritical R criticalK scale)

theorem le_stage_cut {count scale x : ℕ} {R : ℕ × ℕ}
    (hCount : x < remainingCountCutoff count R) (hCrit : x ≤ scaledCritical R criticalK scale) :
    x ≤ stageCut count scale R :=
  le_min (Nat.le_sub_one_of_lt hCount) hCrit

def criticalFirstChoices (b c : ℕ) : List ℕ :=
  let C := stageCut 11 8 (nearPrefixProducts b c [])
  (nearMinimumCandidateList b c).filter fun p => decide (p ≤ C)

def criticalSecondChoices (b c p : ℕ) : List ℕ :=
  let R := nearPrefixProducts b c [p]
  let used := (availableFactors b c).filter fun d => d ∣ p + 1
  (secondRaw b c p).filter fun q => decide (q ≤ stageCut 10 7 R ∧
    p < q ∧ lowerThreshold R < q ∧ q < closeSecondLimit b c p ∧ ¬ excludedFactor c ∣ q + 1 ∧
      ∀ d ∈ used, ¬ d ∣ q + 1)

def criticalThirdChoices (b c p q : ℕ) : List ℕ :=
  let R := nearPrefixProducts b c [p,q]
  let T := lowerThreshold R
  let used := (insert p (availableFactors b c)).filter fun d => d ∣ p + 1 ∨ d ∣ q + 1
  (rawList b c (fun d => d = p ∨ d = q)).filter fun r => decide (r ≤ stageCut 9 6 R ∧
    q < r ∧ T < r ∧ r < 256 * T + 1 ∧ ¬ excludedFactor c ∣ r + 1 ∧
      ∀ d ∈ used, ¬ d ∣ r + 1)

/-- Traverse the original first three catalogs with the new count and scale cutoffs. -/
def criticalHeads (b c : ℕ) : List (ℕ × ℕ × ℕ) :=
  (criticalFirstChoices b c).flatMap fun p =>
    (criticalSecondChoices b c p).flatMap fun q =>
      (criticalThirdChoices b c p q).map fun r => (p,q,r)

theorem critical_head_mem {b c p q r : ℕ}
    (hp : p ∈ nearMinimumCandidates b c)
    (hq : q ∈ nearSecondCandidates b c p) (hr : r ∈ nearThirdCandidates b c p q)
    (hpHi : p ≤ stageCut 11 8 (nearPrefixProducts b c []))
    (hqHi : q ≤ stageCut 10 7 (nearPrefixProducts b c [p]))
    (hrHi : r ≤ stageCut 9 6 (nearPrefixProducts b c [p,q])) :
    (p,q,r) ∈ criticalHeads b c := by
  have hpIn : p ∈ criticalFirstChoices b c :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hp,decide_eq_true hpHi⟩
  have hqIn : q ∈ criticalSecondChoices b c p :=
    List.mem_filter.mpr ⟨second_mem_raw hq,decide_eq_true ⟨hqHi,(Finset.mem_filter.mp hq).2⟩⟩
  have hrIn : r ∈ criticalThirdChoices b c p q :=
    List.mem_filter.mpr ⟨raw_list_mem (Finset.mem_filter.mp hr).1,
      decide_eq_true ⟨hrHi,(Finset.mem_filter.mp hr).2⟩⟩
  exact List.mem_flatMap.mpr ⟨p,hpIn,List.mem_flatMap.mpr ⟨q,hqIn,List.mem_map.mpr ⟨r,hrIn,rfl⟩⟩⟩

end OMA.Erdos1052Z11NearExactTwelveEighthCritical
