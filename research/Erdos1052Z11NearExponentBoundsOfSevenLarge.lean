import Erdos1052Z11NearBinaryBoundOfMixedPrefix
import Erdos1052Z11NearEighteenDenominatorModel

namespace OMA.Erdos1052Z11NearExponentBoundsOfSevenLarge

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix_of_scale)
open OMA.Erdos1052Z11NearBinaryBoundOfMixedPrefix
  (nearDenominatorBase core45_near_binary_lt_109634_of_mixed_prefix)
open OMA.Erdos1052Z11NearEighteenDenominatorModel
  (core45_near_eighteen_denominator_model core45_near_eighteen_exponents_bounded)

set_option maxRecDepth 10000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 700

/-- The seven large exteriors leave an explicit finite window for both
seed exponents in every close profile. -/
theorem core45_near_exponent_bounds_of_seven_large {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card = 7 → padicValNat 2 n ≤ 109630 ∧ n.factorization 11 ≤ 124634 := by
  intro P T G hCount hG
  have hModel := core45_near_eighteen_denominator_model h hS hm4 he4 hb hCore hc hcD hCount hG
  obtain ⟨hDCard,hDPos,hRPos,hDen,hBalance⟩ := hModel
  have hScale := (Nat.mul_le_mul_left 1022 hDen).trans_lt
    (by decide +kernel : 1022 * 10 ^ 504 < nearDenominatorBase)
  have hPrefix := exists_mixed_denominator_prefix_of_scale (k := 4)
    hDCard.le (by omega) hDPos hRPos hScale hBalance
  have hm := core45_near_binary_lt_109634_of_mixed_prefix
    h hS hm4 he4 hb hCore hc hcD hCount hG ⟨hDCard,hDPos,hRPos,hDen,hBalance⟩ hPrefix
  have he := (core45_near_eighteen_exponents_bounded h hS hm4 he4 hb hCore hc hcD hCount hG).2
  exact ⟨by omega, he⟩

#print axioms core45_near_exponent_bounds_of_seven_large

end OMA.Erdos1052Z11NearExponentBoundsOfSevenLarge
