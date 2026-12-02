import Erdos1052Z11NearEightLargeActualNinth
import Erdos1052Z11NearEightLargeGapGuards
import Erdos1052Z11NearEightLargePrefixTraversal
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEighteenTenSmall
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEightLargeClosureOfChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenTenSmall (core45_near_eighteen_large_and_small)
open OMA.Erdos1052Z11NearEightLargeActualNinth (core45_near_eight_large_actual_ninth)
open OMA.Erdos1052Z11NearEightLargeWindows
  (nearEightGapNum nearEightGapDen nearEightLargeMayFillGap near_eight_large_ninth_window_false)
open OMA.Erdos1052Z11NearEightLargeGapGuards
  (NearEightLargeOrderedGuards ordered_guards_of_gap near_prefix_denominator_pos_of_append)
open OMA.Erdos1052Z11NearEightLargePrefixTraversal
  (NearEightLargePrefixGuards nearEightLargeProfileCheck near_eight_large_leaf_of_profile_check)
open OMA.Erdos1052Z11NearEightLargeLateTraversal
  (nearEightLargeAtSixth near_eight_large_leaf_of_suffix_check)
open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHead_mem squareFourth_mem squareFifth_mem squareSixth_mem)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearFourteenNinthCut (NearFourteenEightCatalogs)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree)
open OMA.Erdos1052Z11NearSquareModulusGate (squareEighthModuloCheck squareEighthModulus)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open private ratio_weight from Erdos1052Z11EightExteriorSixGapSieve
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

/-- The certified ninth windows exclude an ordered prefix in the given
gap, independently of how the tail estimate was obtained. -/
theorem near_contradiction_of_checked_ninth {n b c p q r s t u v w z : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCheck : nearEightLargeProfileCheck nearEightLargeMayFillGap nearEightLargeAtSixth b c = true)
    (hCat : NearFourteenEightCatalogs b c p q r s t u v w)
    (hOuter : ∀ x ∈ [p,q,r,s,t,u,v,w,z],
      x ∈ ((n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))) \
        insert c (coreWith2179742219647188991 b))
    (hOrder : ([p,q,r,s,t,u,v,w,z] : List ℕ).Pairwise (· < ·))
    (hDen8 : 0 < (nearPrefixProducts b c [p,q,r,s,t,u,v,w]).2)
    (hzTree : z ∈ nearNinePrimeTree.toList) (hwz : w < z)
    (hzAbove : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v,w]) < z)
    (hGap : let R := nearPrefixProducts b c [p,q,r,s,t,u,v,w]
      2 - (((R.1 : ℚ) / R.2) * W z) < (16 : ℚ) / 10 ^ 45)
    (hzHi : z < 3 * 10 ^ 37 + 7) (huCap : u < 481 * 10 ^ 26) (hwCap : w < 201 * 10 ^ 29)
    (hModV : squareEighthModuloCheck
      (squareEighthModulus b c ([p,q,r,s,t,u] : List ℕ).toFinset) v = true)
    (hModW : squareEighthModuloCheck
      (squareEighthModulus b c ([p,q,r,s,t,u,v] : List ℕ).toFinset) w = true) : False := by
  let R0 := nearPrefixProducts b c []
  let R8 := nearPrefixProducts b c [p,q,r,s,t,u,v,w]
  let xs : List ℕ := [p,q,r,s,t,u,v,w,z]
  have hPos (a : ℕ) (ha : a ∈ xs) : 0 < a :=
    (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
        (Finset.mem_sdiff.mp (hOuter a ha)).1))).pos
  have hzPos : 0 < z := hPos z (by simp [xs])
  have hDen0 : 0 < R0.2 :=
    near_prefix_denominator_pos_of_append (xs := []) (ys := [p,q,r,s,t,u,v,w]) hDen8
  have hGap9 : let A := xs.foldl extendProducts R0
      2 - (A.1 : ℚ) / A.2 < (nearEightGapNum : ℚ) / nearEightGapDen := by
    change 2 - (((R8.1 * (z + 1) : ℕ) : ℚ) / ((R8.2 * z : ℕ) : ℚ)) <
      (nearEightGapNum : ℚ) / nearEightGapDen
    rw [← ratio_weight hzPos]
    exact hGap
  have hGuards := ordered_guards_of_gap hDen0 hPos hOrder hGap9
  rcases hGuards with ⟨hp,hq,hr,hs,ht,hu,hv,hw,hz,_⟩
  have hEarly : NearEightLargePrefixGuards nearEightLargeMayFillGap b c p q r s t u :=
    ⟨hp,hq,hr,hs,ht,hu⟩
  have hHead := squareHead_mem hCat.first hCat.second hCat.third hCat.firstCut hCat.secondCut hCat.thirdCut
  have hsMem := squareFourth_mem hb hc hCat.fourth hCat.fourthCut
  have htMem := squareFifth_mem hb hc hCat.first hCat.second hCat.third hCat.fourth hCat.fifth hCat.fifthCut
  have huMem := squareSixth_mem hb hc hCat.first hCat.second hCat.third hCat.fourth hCat.fifth hCat.sixth huCap
  have hLeaf := near_eight_large_leaf_of_profile_check hCheck hHead hsMem htMem huMem hEarly
  have hNodup6 := (hOrder.sublist (List.sublist_append_left [p,q,r,s,t,u] [v,w,z])).imp ne_of_lt
  have hNodup7 := (hOrder.sublist (List.sublist_append_left [p,q,r,s,t,u,v] [w,z])).imp ne_of_lt
  have hClear := near_eight_large_leaf_of_suffix_check hb hc hCat hLeaf hNodup6 hNodup7
    hModV hModW hv hwCap hw
  exact near_eight_large_ninth_window_false hClear hzTree hwz hzAbove hzHi hz

/-- The checked ninth windows exclude eight large primes in the close
profiles with at most eighteen simple exteriors. -/
theorem core45_near_seven_large_of_profile_check {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hCheck : nearEightLargeProfileCheck nearEightLargeMayFillGap nearEightLargeAtSixth b c = true) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card = 7 := by
  intro P T G hCount
  obtain ⟨_, hLo, hHi, _⟩ := core45_near_eighteen_large_and_small
    h hS hm4 he4 hb hCore hc hcD hCount
  change 7 ≤ G.card at hLo
  change G.card ≤ 8 at hHi
  by_contra hNotSeven
  have hEight : G.card = 8 := by omega
  obtain ⟨p,q,r,s,t,u,v,w,z,hCat,hOuter,hOrder,hDen8,hzTree,_,hwz,hzAbove,hGap,
    _,hzHi,huCap,hwCap,hModV,hModW⟩ :=
    core45_near_eight_large_actual_ninth h hS hm4 he4 hb hCore hc hcD hCount hEight
  exact near_contradiction_of_checked_ninth (n := n) hb hc hCheck hCat hOuter hOrder hDen8
    hzTree hwz hzAbove hGap hzHi huCap hwCap hModV hModW

#print axioms near_contradiction_of_checked_ninth
#print axioms core45_near_seven_large_of_profile_check

end OMA.Erdos1052Z11NearEightLargeClosureOfChecks
