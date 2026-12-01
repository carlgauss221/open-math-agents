import Erdos1052Z11NearHeavyPrefixHeadIndexAt2446
import Erdos1052Z11NearExactTenSeedHeadCoverage
import Erdos1052Z11NearExactTwelveEighthSuffixCoverage
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.List.Sort
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidateList nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearEightCandidates
  (nearEightCoreCandidates nearEightSourcePairs)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (rawList raw_list_mem)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors excludedFactor)
open OMA.Erdos1052Z11NearSecondData (closeSecondLimit)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private secondRaw second_mem_raw from Erdos1052Z11NearExactTenSeedHeadCoverage
open private fourthSupport from Erdos1052Z11NearExactTwelveEighthSuffixCoverage

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

/-- The binary valuations of the close prime and the four chosen successors. -/
def nearHeadWeight (c p q r s : ℕ) : ℕ :=
  padicValNat 2 (c + 1) + padicValNat 2 (p + 1) + padicValNat 2 (q + 1) +
    padicValNat 2 (r + 1) + padicValNat 2 (s + 1)

def exactSecondChoicesAt2446 (b c p : ℕ) : List ℕ :=
  let T := lowerThreshold (nearPrefixProducts b c [p])
  let used := (availableFactors b c).filter fun d => d ∣ p + 1
  (secondRaw b c p).filter fun q => decide (p < q ∧ T < q ∧ q < closeSecondLimit b c p ∧
    ¬ excludedFactor c ∣ q + 1 ∧ ∀ d ∈ used, ¬ d ∣ q + 1)

private def thirdHeadSupport (b c p q r : ℕ) : Prop :=
  let used := (insert p (availableFactors b c)).filter fun d => d ∣ p + 1 ∨ d ∣ q + 1
  ¬ excludedFactor c ∣ r + 1 ∧ ∀ d ∈ used, ¬ d ∣ r + 1

private instance (b c p q r : ℕ) : Decidable (thirdHeadSupport b c p q r) := by
  unfold thirdHeadSupport
  infer_instance

def exactThirdChoicesAt2446 (b c p q : ℕ) : List ℕ :=
  let T := lowerThreshold (nearPrefixProducts b c [p,q])
  (nearRankFourWindow b c (fun d => d = p ∨ d = q) (max q T) (256 * T)).filter fun r =>
    decide (thirdHeadSupport b c p q r)

def exactFourthChoicesAt2446 (b c p q r : ℕ) : List ℕ :=
  let T := lowerThreshold (nearPrefixProducts b c [p,q,r])
  (nearRankFourWindow b c (fun d => d = p ∨ d = q ∨ d = r) (max r T) (72 * T)).filter fun s =>
    decide (fourthSupport b c p q r s)

/-- The high-weight rows for a fixed pair in the exact traversal. -/
def computedHighRowsAtSecond (b c p q : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  ((exactThirdChoicesAt2446 b c p q).insertionSort (· ≤ ·)).flatMap fun r =>
    (((exactFourthChoicesAt2446 b c p q r).filter fun s =>
      decide (108 ≤ nearHeadWeight c p q r s)).insertionSort (· ≤ ·)).map fun s => (p,q,r,s)

/-- The lexicographic head list computed directly from the candidate filters. -/
def computedNearHighHeadRows (b c p : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  if p ∈ nearMinimumCandidateList b c then
    ((exactSecondChoicesAt2446 b c p).insertionSort (· ≤ ·)).flatMap (computedHighRowsAtSecond b c p)
  else []

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
