import Erdos1052Z11SixLargeElevenBound
import Erdos1052Z11ShortDivisorOfCompositeEleven
import Erdos1052Z11BoundedLargeElevenDivisor
import Erdos1052Z11BoundedElevenDivisorTailGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargePrimeElevenHalf

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeBinaryBound (core45_m_lt_28406_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenBound (core45_e_lt_122779_at_six_large)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11FiveLargeElevenRefinement (core45_binary_folded_eleven_support_data_for_tail)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_short_divisor_of_composite_eleven)
open OMA.Erdos1052Z11BoundedLargeElevenDivisor (core45_bounded_large_eleven_divisor)
open OMA.Erdos1052Z11BoundedElevenDivisorTailGap (no_balance_after_bounded_eleven_divisor)
open private W weight_one from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 100000

/-- With at most eighteen exterior primes and at most six above \(10^{45}\),
the eleven half-index is prime in either 45-prime core. -/
theorem core45_eleven_half_prime_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → (n.factorization 11 / 2).Prime := by
  dsimp only
  intro hCount hG
  by_contra hComposite
  have heHi := core45_e_lt_122779_at_six_large h hS hm4 he4 hb hCore hCount hG
  obtain ⟨heLo, p, hp, hpD⟩ :=
    core45_short_divisor_of_composite_eleven h hS hm4 he4 hb hCore heHi hComposite
  obtain ⟨y, hyG, hyD, hyBound⟩ :=
    core45_bounded_large_eleven_divisor h hS hm4 he4 hb hCore hCount hp hpD
  obtain ⟨r, hr, _, _, _, _, _, _, _, hrBig, hrB, hrE, _⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
  have hrG := Finset.mem_filter.mpr
    ⟨hr, (by decide +kernel : (10 : ℕ) ^ 45 ≤ 10 ^ 77).trans_lt hrBig⟩
  have hSmall := (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).2
  obtain ⟨D, hP, hDP, hTail, hV, hVCard, hSupport, hDenD, hBalance⟩ :=
    core45_binary_folded_eleven_support_data_for_tail (k := 4) (M := 10 ^ 361)
      h hS hm4 he4 hb hCore hCount hG ⟨r, hrG, hrB, hrE⟩ hSmall
  have hm := core45_m_lt_28406_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hDen : 2 ^ padicValNat 2 n * (10 ^ 194 * 10 ^ 361) ≤ 10 ^ (9107 - 2) := calc
    _ ≤ 2 ^ 28402 * (10 ^ 194 * 10 ^ 361) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    _ ≤ _ := by decide +kernel
  have hSeed : (122 : ℕ) * 10 ^ 361 * 10 ^ 401 * 10 ^ (6 * (9107 + 401)) ≤
      11 ^ n.factorization 11 :=
    (by decide +kernel : (122 : ℕ) * 10 ^ 361 * 10 ^ 401 * 10 ^ (6 * (9107 + 401)) ≤
      11 ^ 72962).trans (Nat.pow_le_pow_right (by decide) heLo)
  exact no_balance_after_bounded_eleven_divisor (a := 9107) (b := 401)
    (zero_lt_one.trans_le (weight_one (2 ^ padicValNat 2 n))) hP hDP hTail hV hVCard
    (by decide +kernel) hSupport (by decide) (hDenD.trans hDen)
    (Finset.mem_filter.mpr ⟨hyG, hyD⟩) hyBound.le hSeed hBalance

#print axioms core45_eleven_half_prime_at_six_large

end OMA.Erdos1052Z11SixLargePrimeElevenHalf
