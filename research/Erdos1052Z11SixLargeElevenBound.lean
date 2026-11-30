import Erdos1052Z11SixLargeBinaryBound
import Erdos1052Z11FiveLargeElevenRefinement
import Erdos1052Z11ThreeElevenDivisorsTailGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeElevenBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11SixLargeSmallSupport
  (core45_small_support_product_at_eighteen core45_far_small_support_bounds_at_eighteen)
open OMA.Erdos1052Z11SixLargeBinaryBound
  (core45_m_lt_28406_at_six_large core45_far_m_lt_28086_at_six_large)
open OMA.Erdos1052Z11FiveLargeElevenRefinement (core45_binary_folded_eleven_support_data_for_tail)
open OMA.Erdos1052Z11ThreeElevenDivisorsTailGap (no_balance_with_three_eleven_divisors)
open private W weight_one from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 160000

private theorem eleven_bound_of_small_product {n b M a eMax : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hM : 0 < M) (ha : 2 ≤ a)
    (hDen : 2 ^ padicValNat 2 n * (10 ^ 194 * M) ≤ 10 ^ (a - 2))
    (hSeed : 122 * M * 10 ^ (14 * a) ≤ (11 : ℕ) ^ eMax) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → (∏ p ∈ S, p) ≤ M → n.factorization 11 < eMax := by
  dsimp only
  intro hCount hG hSmall
  by_contra! he
  obtain ⟨r, hr, _, _, _, _, _, _, _, hrBig, hrB, hrE, _⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
  have hrG := Finset.mem_filter.mpr
    ⟨hr, (by decide +kernel : (10 : ℕ) ^ 45 ≤ 10 ^ 77).trans_lt hrBig⟩
  obtain ⟨D, hP, hDP, hTail, hV, hVCard, hSupport, hDenD, hBalance⟩ :=
    core45_binary_folded_eleven_support_data_for_tail (k := 4) h hS hm4 he4 hb hCore
      hCount hG ⟨r, hrG, hrB, hrE⟩ hSmall
  exact no_balance_with_three_eleven_divisors (a := a)
    (zero_lt_one.trans_le (weight_one (2 ^ padicValNat 2 n))) hP hDP hTail hV hVCard
    (Nat.mul_pos (by decide) hM) hSupport ha (hDenD.trans hDen)
    (hSeed.trans (Nat.pow_le_pow_right (by decide) he)) hBalance

/-- There are at most three large eleven-seed primes in the four exteriors
left after folding the binary seed. This bounds the eleven exponent. -/
theorem core45_e_lt_122779_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 → n.factorization 11 < 122779 := by
  dsimp only
  intro hCount hG
  have hm := core45_m_lt_28406_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hSmall := (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).2
  have hDen : 2 ^ padicValNat 2 n * (10 ^ 194 * 10 ^ 361) ≤ 10 ^ (9107 - 2) := calc
    _ ≤ 2 ^ 28402 * (10 ^ 194 * 10 ^ 361) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    _ ≤ _ := by decide +kernel
  exact eleven_bound_of_small_product (M := 10 ^ 361) (a := 9107)
    h hS hm4 he4 hb hCore (by decide +kernel) (by decide) hDen (by decide +kernel)
    hCount hG hSmall

/-- The far profile has a smaller folded denominator and hence a lower
eleven exponent bound. -/
theorem core45_far_e_lt_121402_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 → n.factorization 11 < 121402 := by
  dsimp only
  intro hCount hG
  have hm := core45_far_m_lt_28086_at_six_large h hS hm4 he4 hb hCore hAbsent hCount hG
  obtain ⟨hLarge, _, _, _, hSmall⟩ :=
    core45_far_small_support_bounds_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount
  have hDen : 2 ^ padicValNat 2 n * (10 ^ 194 * 10 ^ 355) ≤ 10 ^ (9005 - 2) := calc
    _ ≤ 2 ^ 28082 * (10 ^ 194 * 10 ^ 355) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    _ ≤ _ := by decide +kernel
  exact eleven_bound_of_small_product (M := 10 ^ 355) (a := 9005)
    h hS hm4 he4 hb hCore (by decide +kernel) (by decide) hDen (by decide +kernel)
    hCount hG (hSmall.trans (Nat.pow_le_pow_right (by decide) (by omega)))

#print axioms core45_e_lt_122779_at_six_large
#print axioms core45_far_e_lt_121402_at_six_large

end OMA.Erdos1052Z11SixLargeElevenBound
