import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearFourteenNinthCut
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearModuloCoverage

open OMA.Erdos1052Z11NearModuloTraversal
open OMA.Erdos1052Z11NearFourteenNinthCut (NearFourteenEightCatalogs)
open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHead_mem squareFourth_mem squareFifth_mem squareSixth_mem)
open OMA.Erdos1052Z11NearSquareLateTraversal (squareSeventh_mem squareSeventhChoices)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (beforeEighthTree beforeEighthTable before_eighth_of_catalogs)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (coreTreeWindow)
open OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog (w_tree_valid)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearSquareModulusGate
  (squareEighthModulusFromProducts squareEighthCoreOddProduct squareEighthModuloCheck
    squareEighthModulus square_eighth_modulus_list_eq)
open OMA.Erdos1052Z11ThresholdNinthGap
  (scaledThreshold scaled_threshold_div thresholdScale thresholdNinthGapCheck ninth_gap_of_threshold_check)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open private mem_core_tree_window from Erdos1052Z11NearExactTenSeedCoreIndex
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000

/-- A modular head check delivers the gap on each of its compatible cataloged pairs. -/
theorem ninth_gap_of_modulo_head {b c p q r s t u v w z : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCheck : thresholdHeadCheck b c (p,q,r) = true)
    (hCat : NearFourteenEightCatalogs b c p q r s t u v w)
    (huCap : u < 481 * 10 ^ 26) (hwCap : w < 201 * 10 ^ 29)
    (hNodup6 : ([p,q,r,s,t,u] : List ℕ).Nodup)
    (hNodup7 : ([p,q,r,s,t,u,v] : List ℕ).Nodup)
    (hMod6 : squareEighthModuloCheck (squareEighthModulus b c ([p,q,r,s,t,u] : List ℕ).toFinset) v = true)
    (hMod7 : squareEighthModuloCheck (squareEighthModulus b c ([p,q,r,s,t,u,v] : List ℕ).toFinset) w = true)
    (hwz : w < z)
    (hwOrder : w ≤ 2 * lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) + 2)
    (hGap : (extendProducts (nearPrefixProducts b c [p,q,r,s,t,u,v]) w).1 <
      2 * (extendProducts (nearPrefixProducts b c [p,q,r,s,t,u,v]) w).2)
    (hz : lowerThreshold (extendProducts (nearPrefixProducts b c [p,q,r,s,t,u,v]) w) < z) :
    let R8 := extendProducts (nearPrefixProducts b c [p,q,r,s,t,u,v]) w
    (1 : ℚ) / 2 ^ 232 < 2 - (((R8.1 : ℚ) / R8.2) * W z) := by
  let U6 : List ℕ := [p,q,r,s,t,u]
  let U7 : List ℕ := U6 ++ [v]
  let R6 := nearPrefixProducts b c U6
  let R7 := extendProducts R6 v
  let T6 := lowerThreshold R6
  let T7 := lowerThreshold R7
  let coreMass := squareEighthCoreOddProduct b c
  let mass := U6.prod
  let successors := (U6.map (· + 1)).prod
  let M6 := squareEighthModulusFromProducts coreMass mass successors
  let M7 := squareEighthModulusFromProducts coreMass (mass * v) (successors * (v + 1))
  have hM6 : M6 = squareEighthModulus b c U6.toFinset :=
    square_eighth_modulus_list_eq hNodup6
  have hM7 : M7 = squareEighthModulus b c U7.toFinset := by
    rw [← square_eighth_modulus_list_eq (b := b) (c := c) (earlier := U7) hNodup7]
    simp only [U7, M7, coreMass, mass, successors, List.prod_append, List.map_append,
      List.prod_cons, List.prod_nil, List.map_cons, List.map_nil, mul_one]
  have hs := squareFourth_mem hb hc hCat.fourth hCat.fourthCut
  have ht := squareFifth_mem hb hc hCat.first hCat.second hCat.third hCat.fourth hCat.fifth hCat.fifthCut
  have hu := squareSixth_mem hb hc hCat.first hCat.second hCat.third hCat.fourth hCat.fifth hCat.sixth huCap
  have hFourth := List.all_eq_true.mp hCheck s hs
  have hFifth := List.all_eq_true.mp hFourth t ht
  have hSixth := List.all_eq_true.mp hFifth u hu
  change thresholdAtSixth b c u U6 R6 = true at hSixth
  have hT6 : T6 ≤ 17 * 10 ^ 28 := hCat.sixthThreshold
  rw [thresholdAtSixth, if_pos hT6] at hSixth
  have hVTable : v ∈ beforeEighthTable b c := before_eighth_of_catalogs hb hc
    hCat.first hCat.second hCat.third hCat.fourth hCat.fifth hCat.sixth hCat.seventh (by simp)
  have hvOld := squareSeventh_mem hb hc hCat.seventh hVTable
  have hv : v ∈ coreTreeWindow (beforeEighthTree b c) (max u T6)
    (min (remainingCountCutoff 5 R6 - 1) (851 * 10 ^ 27 - 1)) :=
    (List.mem_filter.mp (List.mem_filter.mp hvOld).1).1
  have hV := List.all_eq_true.mp hSixth v hv
  change (!squareEighthModuloCheck M6 v || thresholdAtSeventh b c v mass successors R6) = true at hV
  change squareEighthModuloCheck (squareEighthModulus b c U6.toFinset) v = true at hMod6
  have hSeventh : thresholdAtSeventh b c v mass successors R6 = true := by
    simpa only [hM6, hMod6, Bool.not_true, Bool.false_or] using hV
  have hT7 : T7 ≤ 5 * 10 ^ 30 := hCat.seventhThreshold
  have hw : w ∈ orderedEighthWindow b c v T7 :=
    mem_core_tree_window (w_tree_valid hb hc) hCat.eighth hCat.eighthLower
      (le_min hwOrder (Nat.le_sub_one_of_lt hwCap))
  unfold thresholdAtSeventh at hSeventh
  dsimp only at hSeventh
  rw [scaled_threshold_div] at hSeventh
  have hT7' : lowerThreshold (extendProducts R6 v) ≤ 5 * 10 ^ 30 := hT7
  rw [if_pos hT7'] at hSeventh
  have hW := List.all_eq_true.mp hSeventh w hw
  change (!squareEighthModuloCheck M7 w || thresholdNinthGapCheck (scaledThreshold R7) w) = true at hW
  change squareEighthModuloCheck (squareEighthModulus b c U7.toFinset) w = true at hMod7
  have hLeaf : thresholdNinthGapCheck (scaledThreshold R7) w = true := by
    simpa only [hM7, hMod7, Bool.not_true, Bool.false_or] using hW
  exact ninth_gap_of_threshold_check ((Nat.zero_le _).trans_lt hCat.eighthLower) hwz hGap hz hLeaf

/-- The modular traversal delivers its gap on every compatible cataloged pair. -/
theorem ninth_gap_of_modulo_profile {b c p q r s t u v w z : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCheck : thresholdProfileCheck b c = true)
    (hCat : NearFourteenEightCatalogs b c p q r s t u v w)
    (huCap : u < 481 * 10 ^ 26) (hwCap : w < 201 * 10 ^ 29)
    (hNodup6 : ([p,q,r,s,t,u] : List ℕ).Nodup)
    (hNodup7 : ([p,q,r,s,t,u,v] : List ℕ).Nodup)
    (hMod6 : squareEighthModuloCheck (squareEighthModulus b c ([p,q,r,s,t,u] : List ℕ).toFinset) v = true)
    (hMod7 : squareEighthModuloCheck (squareEighthModulus b c ([p,q,r,s,t,u,v] : List ℕ).toFinset) w = true)
    (hwz : w < z)
    (hwOrder : w ≤ 2 * lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) + 2)
    (hGap : (extendProducts (nearPrefixProducts b c [p,q,r,s,t,u,v]) w).1 <
      2 * (extendProducts (nearPrefixProducts b c [p,q,r,s,t,u,v]) w).2)
    (hz : lowerThreshold (extendProducts (nearPrefixProducts b c [p,q,r,s,t,u,v]) w) < z) :
    let R8 := extendProducts (nearPrefixProducts b c [p,q,r,s,t,u,v]) w
    (1 : ℚ) / 2 ^ 232 < 2 - (((R8.1 : ℚ) / R8.2) * W z) := by
  have hHead := squareHead_mem hCat.first hCat.second hCat.third hCat.firstCut hCat.secondCut hCat.thirdCut
  exact ninth_gap_of_modulo_head hb hc (List.all_eq_true.mp hCheck (p,q,r) hHead) hCat huCap hwCap
    hNodup6 hNodup7 hMod6 hMod7 hwz hwOrder hGap hz

end OMA.Erdos1052Z11NearModuloCoverage
