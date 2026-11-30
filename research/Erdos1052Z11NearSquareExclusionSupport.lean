import Erdos1052Z11NearSquareTraversal
import Erdos1052Z11NearFourteenElevenSquareNinth
import Erdos1052Z11NearFourteenNinthCut
import Erdos1052Z11NearFourteenElevenHalfCases
import Erdos1052Z11OrderedCriticalNinthUpper
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSquareExclusionSupport

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourteenElevenHalfCases (core45_fourteen_half_exponents)
open OMA.Erdos1052Z11NearFourteenElevenSquareNinth (near_fourteen_eleven_square_ninth_catalogs)
open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareHead_mem squareFourth_mem squareFifth_mem squareSixth_mem)
open OMA.Erdos1052Z11NearSquareLateTraversal
  (squareSeventh_mem squareEighth_mem square_leaf_of_suffix_check)
open OMA.Erdos1052Z11NearSquareTraversal (squareHeadCheck squareProfileCheck)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (beforeEighthTable before_eighth_of_catalogs)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11OrderedCriticalNinthUpper (ordered_critical_ninth_upper)
open OMA.Erdos1052Z11SquareNinthGap (squareNinthGapCheck square_ninth_gap_of_check)
open OMA.Erdos1052Z11NearFourteenNinthCut (NearFourteenEightCatalogs)
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

/-- A checked head covers its cataloged eighth entries in the smaller ordered window. -/
theorem eighth_gap_check_of_head_catalogs {b c p q r s t u v w : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hCheck : squareHeadCheck b c (p,q,r) = true)
    (hCat : NearFourteenEightCatalogs b c p q r s t u v w)
    (huCap : u < 481 * 10 ^ 26) (hwCap : w < 201 * 10 ^ 29)
    (hwOrder : w ≤ 2 * lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) + 2) :
    squareNinthGapCheck (nearPrefixProducts b c [p,q,r,s,t,u,v]) w = true := by
  have hs := squareFourth_mem hb hc hCat.fourth hCat.fourthCut
  have ht := squareFifth_mem hb hc hCat.first hCat.second hCat.third hCat.fourth hCat.fifth hCat.fifthCut
  have hu := squareSixth_mem hb hc hCat.first hCat.second hCat.third hCat.fourth hCat.fifth hCat.sixth huCap
  have hFourth := List.all_eq_true.mp hCheck s hs
  have hFifth := List.all_eq_true.mp hFourth t ht
  have hSuffix := List.all_eq_true.mp hFifth u hu
  have hVTable : v ∈ beforeEighthTable b c := before_eighth_of_catalogs hb hc
    hCat.first hCat.second hCat.third hCat.fourth hCat.fifth hCat.sixth hCat.seventh (by simp)
  have hv := squareSeventh_mem hb hc hCat.seventh hVTable
  have hw := squareEighth_mem hb hc hCat.eighth hCat.eighthLower hwOrder hCat.eighthCut hwCap
  exact square_leaf_of_suffix_check hSuffix hCat.sixthThreshold hCat.seventhThreshold hv hw

/-- A verified traversal checks every eighth entry in the smaller ordered window. -/
theorem eighth_gap_check_of_catalogs {b c p q r s t u v w : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hCheck : squareProfileCheck b c = true)
    (hCat : NearFourteenEightCatalogs b c p q r s t u v w)
    (huCap : u < 481 * 10 ^ 26) (hwCap : w < 201 * 10 ^ 29)
    (hwOrder : w ≤ 2 * lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) + 2) :
    squareNinthGapCheck (nearPrefixProducts b c [p,q,r,s,t,u,v]) w = true := by
  have hHead := squareHead_mem hCat.first hCat.second hCat.third hCat.firstCut hCat.secondCut hCat.thirdCut
  exact eighth_gap_check_of_head_catalogs hb hc (List.all_eq_true.mp hCheck (p,q,r) hHead)
    hCat huCap hwCap hwOrder

/-- The profile gap check excludes a square eleven half-exponent directly on the integer. -/
theorem exclude_near_fourteen_eleven_square_of_check {n b c k : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hk : k.Prime) (hkLo : 191 ≤ k) (hSquare : n.factorization 11 / 2 = k ^ 2)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 14)
    (hCheck : squareProfileCheck b c = true) : False := by
  obtain ⟨p,q,r,s,t,u,v,w,z,_,_,_,_,hZ,_,hTiny,_,_,_,_,_,huCap,_,hwCap,_,hData⟩ :=
    near_fourteen_eleven_square_ninth_catalogs h hS hm4 he4 hb hCore hc hcD hk hkLo hSquare hCount
  let R6 := nearPrefixProducts b c [p,q,r,s,t,u]
  let R7 := extendProducts R6 v
  let R8 := extendProducts R7 w
  have hGap8 : R8.1 < 2 * R8.2 := hData.prefixBelowTwo
  have hDen8 : 0 < R8.2 := hData.positiveDenominator
  change z = lowerThreshold R8 + 1 at hZ
  have hwz := hData.eighthLtNinth
  have hwBefore : w < lowerThreshold R8 + 1 := hZ ▸ hwz
  have hwOrder : w ≤ 2 * lowerThreshold R7 + 2 := ordered_critical_ninth_upper hGap8 hwBefore
  have hLeaf := eighth_gap_check_of_catalogs hb hc hCheck hData.catalogs huCap hwCap hwOrder
  have hDen7 : 0 < R7.2 := Nat.pos_of_ne_zero fun hZero => by
    change 0 < R7.2 * w at hDen8
    simp only [hZero, Nat.zero_mul, lt_irrefl] at hDen8
  have hwPos : 0 < w := (Nat.zero_le _).trans_lt hData.catalogs.eighthLower
  have hzAbove : lowerThreshold R8 < z := by rw [hZ]; exact Nat.lt_succ_self _
  have hLargeGap : (126 : ℚ) / 10 ^ 130 < 2 - (((R8.1 : ℚ) / R8.2) * W z) :=
    square_ninth_gap_of_check hDen7 hwPos hGap8 hwz hzAbove hLeaf
  exact hLargeGap.not_ge hTiny

/-- The profile checks leave prime half-exponents on both seeds in the fourteen-exterior window. -/
theorem core45_fourteen_prime_half_exponents_of_checks {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hChecks : ∀ c ∈ closePrimes, squareProfileCheck b c = true) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 14 →
      (padicValNat 2 n / 2).Prime ∧ (n.factorization 11 / 2).Prime := by
  dsimp only
  intro hCount
  obtain ⟨⟨c,hc,hcD⟩,hm,hEleven⟩ := core45_fourteen_half_exponents h hS hm4 he4 hb hCore hCount
  refine ⟨hm,hEleven.resolve_right ?_⟩
  rintro ⟨k,hk,hkLo,hSquare⟩
  exact exclude_near_fourteen_eleven_square_of_check h hS hm4 he4 hb hCore hc hcD hk hkLo hSquare
    hCount (hChecks c hc)

end OMA.Erdos1052Z11NearSquareExclusionSupport
