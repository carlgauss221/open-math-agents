import Erdos1052Z11NearSquareModulusGate
import Erdos1052Z11NearSquareTraversal
import Erdos1052Z11ThresholdNinthGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearModuloTraversal

open OMA.Erdos1052Z11NearSquareEarlyTraversal
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (beforeEighthTree)
open OMA.Erdos1052Z11NearSquareModulusGate
  (squareEighthModulusFromProducts squareEighthCoreOddProduct squareEighthModuloCheck)
open OMA.Erdos1052Z11ThresholdNinthGap
  (scaledThreshold scaled_threshold_div thresholdScale thresholdNinthGapCheck ninth_gap_of_threshold_check)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (coreTreeWindow)
open OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog (WTree w_tree_valid)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (beforeEighthTable before_eighth_of_catalogs)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open private mem_core_tree_window from Erdos1052Z11NearExactTenSeedCoreIndex
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

/-- The eighth candidates in the smaller ordered range. -/
def orderedEighthWindow (b c v T : ℕ) : List ℕ :=
  coreTreeWindow (WTree b c) (max v T) (min (2 * T + 2) (201 * 10 ^ 29 - 1))

/-- Only evaluate the gap at eighth candidates with an admissible successor support. -/
def thresholdAtSeventh (b c v mass successors : ℕ) (R6 : ℕ × ℕ) : Bool :=
  let L := scaledThreshold (extendProducts R6 v)
  let T := L / thresholdScale
  if T ≤ 5 * 10 ^ 30 then
    let modulus := squareEighthModulusFromProducts (squareEighthCoreOddProduct b c)
      (mass * v) (successors * (v + 1))
    (orderedEighthWindow b c v T).all fun w =>
      !squareEighthModuloCheck modulus w || thresholdNinthGapCheck L w
  else true

def thresholdAtSixth (b c u : ℕ) (earlier : List ℕ) (R6 : ℕ × ℕ) : Bool :=
  let T := lowerThreshold R6
  if T ≤ 17 * 10 ^ 28 then
    let lo := max u T
    let hi := min (remainingCountCutoff 5 R6 - 1) (851 * 10 ^ 27 - 1)
    let mass := earlier.prod
    let successors := (earlier.map (· + 1)).prod
    let modulus := squareEighthModulusFromProducts (squareEighthCoreOddProduct b c) mass successors
    (coreTreeWindow (beforeEighthTree b c) lo hi).all fun v =>
      !squareEighthModuloCheck modulus v || thresholdAtSeventh b c v mass successors R6
  else true

def thresholdAtFifth (b c p q r s t : ℕ) (R5 : ℕ × ℕ) : Bool :=
  (squareSixthChoices b c p q r s t R5).all fun u =>
    thresholdAtSixth b c u [p,q,r,s,t,u] (extendProducts R5 u)

def thresholdAtFourth (b c p q r s : ℕ) (R4 : ℕ × ℕ) : Bool :=
  (squareFifthChoices b c p q r s R4).all fun t =>
    thresholdAtFifth b c p q r s t (extendProducts R4 t)

def thresholdHeadFourthCheck (b c : ℕ) (head : ℕ × ℕ × ℕ) (s : ℕ) : Bool :=
  let (p,q,r) := head
  thresholdAtFourth b c p q r s (nearPrefixProducts b c [p,q,r,s])

def thresholdHeadCheck (b c : ℕ) (head : ℕ × ℕ × ℕ) : Bool :=
  let (p,q,r) := head
  (squareFourthChoices b c p q r (nearPrefixProducts b c [p,q,r])).all
    (thresholdHeadFourthCheck b c head)

def thresholdProfileCheck (b c : ℕ) : Bool :=
  (squareHeads b c).all (thresholdHeadCheck b c)

end OMA.Erdos1052Z11NearModuloTraversal
