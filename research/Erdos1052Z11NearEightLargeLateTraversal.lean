import Erdos1052Z11NearEightLargeWindows
import Erdos1052Z11NearFourteenNinthCut
import Erdos1052Z11NearSquareLateTraversal
import Erdos1052Z11NearSquareModulusGate
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEightLargeLateTraversal

open OMA.Erdos1052Z11NearEightLargeWindows
  (nearEightLargeMayFillGap nearEightLargeEighthHi nearEightLargeNinthWindowClear
    near_eight_large_eighth_le_hi)
open OMA.Erdos1052Z11NearFourteenNinthCut (NearFourteenEightCatalogs)
open OMA.Erdos1052Z11NearSquareLateTraversal (squareSeventhChoices squareSeventh_mem)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth
  (beforeEighthTable beforeEighthTree before_eighth_of_catalogs)
open OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog (WTree w_tree_valid)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (coreTreeWindow)
open OMA.Erdos1052Z11NearSquareModulusGate
  (squareEighthModulusFromProducts squareEighthCoreOddProduct squareEighthModuloCheck
    squareEighthModulus square_eighth_modulus_list_eq)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open private mem_core_tree_window from Erdos1052Z11NearExactTenSeedCoreIndex

set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

private def eighthCap (R7 : ℕ × ℕ) : ℕ :=
  min (remainingCountCutoff 4 R7 - 1) (201 * 10 ^ 29 - 1)

private def nearEightLargeAtSeventh (b c v mass successors : ℕ) (R6 : ℕ × ℕ) : Bool :=
  let R7 := extendProducts R6 v
  let T := lowerThreshold R7
  if T ≤ 5 * 10 ^ 30 then
    let modulus := squareEighthModulusFromProducts (squareEighthCoreOddProduct b c)
      (mass * v) (successors * (v + 1))
    (coreTreeWindow (WTree b c) (max v T) (nearEightLargeEighthHi R7 (eighthCap R7))).all
      (fun w => !squareEighthModuloCheck modulus w ||
        nearEightLargeNinthWindowClear (extendProducts R7 w) w)
  else true

/-- Check the ninth-prime interval at every compatible seventh and eighth choice. -/
def nearEightLargeAtSixth (b c u : ℕ) (prior : List ℕ) (R6 : ℕ × ℕ) : Bool :=
  let T := lowerThreshold R6
  if T ≤ 17 * 10 ^ 28 then
    let lo := max u T
    let hi := min (remainingCountCutoff 5 R6 - 1) (851 * 10 ^ 27 - 1)
    let mass := prior.prod
    let successors := (prior.map (· + 1)).prod
    let modulus := squareEighthModulusFromProducts (squareEighthCoreOddProduct b c) mass successors
    (coreTreeWindow (beforeEighthTree b c) lo hi).all fun v =>
      !squareEighthModuloCheck modulus v ||
        (!nearEightLargeMayFillGap R6 3 v || nearEightLargeAtSeventh b c v mass successors R6)
  else true

theorem near_eight_large_leaf_of_suffix_check {b c p q r s t u v w : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCat : NearFourteenEightCatalogs b c p q r s t u v w)
    (hCheck : nearEightLargeAtSixth b c u [p,q,r,s,t,u]
      (nearPrefixProducts b c [p,q,r,s,t,u]) = true)
    (hNodup6 : ([p,q,r,s,t,u] : List ℕ).Nodup)
    (hNodup7 : ([p,q,r,s,t,u,v] : List ℕ).Nodup)
    (hModV : squareEighthModuloCheck
      (squareEighthModulus b c ([p,q,r,s,t,u] : List ℕ).toFinset) v = true)
    (hModW : squareEighthModuloCheck
      (squareEighthModulus b c ([p,q,r,s,t,u,v] : List ℕ).toFinset) w = true)
    (hFillV : nearEightLargeMayFillGap (nearPrefixProducts b c [p,q,r,s,t,u]) 3 v = true)
    (hwCap : w < 201 * 10 ^ 29)
    (hFillW : nearEightLargeMayFillGap (nearPrefixProducts b c [p,q,r,s,t,u,v]) 2 w = true) :
    nearEightLargeNinthWindowClear (nearPrefixProducts b c [p,q,r,s,t,u,v,w]) w = true := by
  let U6 : List ℕ := [p,q,r,s,t,u]
  let U7 : List ℕ := U6 ++ [v]
  let R6 := nearPrefixProducts b c U6
  let R7 := extendProducts R6 v
  let R8 := extendProducts R7 w
  let T6 := lowerThreshold R6
  let T7 := lowerThreshold R7
  let mass := U6.prod
  let successors := (U6.map (· + 1)).prod
  let coreMass := squareEighthCoreOddProduct b c
  let mod6 := squareEighthModulusFromProducts coreMass mass successors
  let mod7 := squareEighthModulusFromProducts coreMass (mass * v) (successors * (v + 1))
  have hvTable : v ∈ beforeEighthTable b c :=
    (before_eighth_of_catalogs hb hc hCat.first hCat.second hCat.third hCat.fourth hCat.fifth
      hCat.sixth hCat.seventh) (by simp)
  have hvRange := List.mem_filter.mp
    (List.mem_filter.mp (squareSeventh_mem hb hc hCat.seventh hvTable)).1
  have hTestV : squareEighthModuloCheck mod6 v = true := by
    change squareEighthModuloCheck
      (squareEighthModulusFromProducts coreMass U6.prod (U6.map (· + 1)).prod) v = true
    rw [square_eighth_modulus_list_eq hNodup6]
    exact hModV
  have hTestW : squareEighthModuloCheck mod7 w = true := by
    have hEq : mod7 = squareEighthModulus b c U7.toFinset := calc
      mod7 = squareEighthModulusFromProducts coreMass U7.prod (U7.map (· + 1)).prod := by
        simp only [mod7, U7, List.map_append, List.prod_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, mass, successors]
      _ = squareEighthModulus b c U7.toFinset :=
        square_eighth_modulus_list_eq (b := b) (c := c) (earlier := U7) hNodup7
    rw [hEq]
    exact hModW
  have hBoundW : w ≤ nearEightLargeEighthHi R7 (eighthCap R7) := by
    apply near_eight_large_eighth_le_hi ((Nat.zero_le _).trans_lt hCat.eighthLower)
      (le_min (Nat.le_sub_one_of_lt hCat.eighthCut) (Nat.le_sub_one_of_lt hwCap)) hFillW
  have hwRange := mem_core_tree_window (w_tree_valid hb hc) hCat.eighth hCat.eighthLower hBoundW
  change nearEightLargeAtSixth b c u U6 R6 = true at hCheck
  unfold nearEightLargeAtSixth at hCheck
  rw [if_pos hCat.sixthThreshold] at hCheck
  have hv := List.all_eq_true.mp hCheck v hvRange.1
  change (!squareEighthModuloCheck mod6 v ||
    (!nearEightLargeMayFillGap R6 3 v || nearEightLargeAtSeventh b c v mass successors R6)) = true at hv
  change nearEightLargeMayFillGap R6 3 v = true at hFillV
  simp only [hTestV, hFillV, Bool.not_true, Bool.false_or] at hv
  unfold nearEightLargeAtSeventh at hv
  have hT7 : lowerThreshold (extendProducts R6 v) ≤ 5 * 10 ^ 30 := hCat.seventhThreshold
  rw [if_pos hT7] at hv
  have hw := List.all_eq_true.mp hv w hwRange
  change (!squareEighthModuloCheck mod7 w || nearEightLargeNinthWindowClear R8 w) = true at hw
  simp only [hTestW, Bool.not_true, Bool.false_or] at hw
  exact hw

#print axioms near_eight_large_leaf_of_suffix_check

end OMA.Erdos1052Z11NearEightLargeLateTraversal
