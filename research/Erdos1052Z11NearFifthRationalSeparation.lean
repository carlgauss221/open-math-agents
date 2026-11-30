import Erdos1052Z11NearFifthTailGap
import Erdos1052Z11NearFifthDenominatorCheck
import Erdos1052Z11FiveTailSuccessorDifference
import Erdos1052Z11FifthGapToRatio

namespace OMA.Erdos1052Z11NearFifthRationalSeparation

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearFourteenNinthCut (NearFourteenEightCatalogs)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearFifthTailGap (core45_near_fifth_tail_gap)
open OMA.Erdos1052Z11NearFifthDenominatorCheck
  (nearFifthDenominatorCheck near_fifth_denominator_check_bounds near_fifth_denominator_check_sound)
open OMA.Erdos1052Z11FiveTailSuccessorDifference
  (fiveTailProduct fiveTailSuccessorProduct fiveTailDifference five_tail_difference_pos
    five_tail_difference_lt_bound five_tail_successor_product_eq_add_difference)
open OMA.Erdos1052Z11FifthGapToRatio (fifth_gap_to_ratio)

set_option maxRecDepth 16000
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 1024

/-- A verified denominator witness for each first-five choice excludes the
sixteen-exterior profile without traversing subsequent choices. -/
theorem core45_near_sixteen_false_of_fifth_denominators {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hWitness : ∀ {p q r s t u v w : ℕ}, NearFourteenEightCatalogs b c p q r s t u v w →
      ∃ den : ℕ, nearFifthDenominatorCheck (nearPrefixProducts b c [p,q,r,s,t]) den = true) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → False := by
  dsimp only
  intro hCount
  obtain ⟨p,q,r,s,t,u,v,w,z,x,hCat,hu,hv,hw,hz,hx,hY,hB,hGapPos,hGapTiny⟩ :=
    core45_near_fifth_tail_gap h hS hm4 he4 hb hCore hc hcD hCount
  let R := nearPrefixProducts b c [p,q,r,s,t]
  let Y := fiveTailProduct u v w z x
  let Q := fiveTailDifference u v w z x
  let Z := fiveTailSuccessorProduct u v w z x
  obtain ⟨den,hDen⟩ := hWitness hCat
  change nearFifthDenominatorCheck R den = true at hDen
  obtain ⟨hDPos,hThreshold⟩ := near_fifth_denominator_check_bounds hDen
  have hQ : 0 < Q := five_tail_difference_pos u v w z x
  have hQCap : Q ≤ 10 ^ 171 := (five_tail_difference_lt_bound hu hv hw hz hx).le
  have hZ : Z = Y + Q := five_tail_successor_product_eq_add_difference u v w z x
  change 0 < 2 - ((R.1 : ℚ) / R.2) * ((Z : ℚ) / Y) at hGapPos
  change 2 - ((R.1 : ℚ) / R.2) * ((Z : ℚ) / Y) < 1 / (10 : ℚ) ^ 428 at hGapTiny
  rw [hZ, Nat.cast_add] at hGapPos hGapTiny
  obtain ⟨hLo,hHi⟩ := fifth_gap_to_ratio hDPos hB hY hQ hThreshold hGapPos hGapTiny
  exact near_fifth_denominator_check_sound hDen hQ hQCap hLo hHi.le

#print axioms core45_near_sixteen_false_of_fifth_denominators

end OMA.Erdos1052Z11NearFifthRationalSeparation
