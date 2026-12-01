import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11ShortDivisorOfCompositeEleven

namespace OMA.Erdos1052Z11FarEighteenElevenHalfCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (core45_thirteen_not_dvd)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eighteen_eleven_exponent_lt_118488)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_short_divisor_of_composite_eleven)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open Erdos1052ElevenExponentExclusions
  (ProductPerfect eleven_half_prime_dvd_ge_191 excluded_additional_half_exponent_divisors)
open Erdos1052ElevenResidueData (prime_between_191_and_419)

/-- With the stated exponent bound, a composite eleven half-index is a
product of two indices from the accepted short list. -/
theorem core45_eleven_half_cases_of_lt_122779 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 < 122779) :
    let t := n.factorization 11 / 2
    191 ≤ t ∧ (t.Prime ∨ t = 191 ^ 2 ∨ t = 191 * 193 ∨ t = 193 ^ 2) := by
  intro t
  have hProduct : ProductPerfect n := ⟨prod_eq_two_mul h, h.2⟩
  have hNo13 := core45_thirteen_not_dvd h hS hm4 he4 hb hCore
  have prime_lower {p : ℕ} (hp : p.Prime) (hpDvd : p ∣ t) : 191 ≤ p :=
    eleven_half_prime_dvd_ge_191 hProduct hS he4 hm4 hNo13 hp hpDvd
  by_cases htPrime : t.Prime
  · exact ⟨prime_lower htPrime (dvd_refl t), Or.inl htPrime⟩
  obtain ⟨heLo, p, hpCases, hpDvd⟩ :=
    core45_short_divisor_of_composite_eleven h hS hm4 he4 hb hCore heHi htPrime
  have htLo : 36481 ≤ t := by dsimp only [t]; omega
  have htHi : t < 61390 := by dsimp only [t]; omega
  have hpLo : 191 ≤ p := by rcases hpCases with rfl | rfl <;> decide
  obtain ⟨u, htEq⟩ := hpDvd
  change t = p * u at htEq
  have huPos : 0 < u := by
    by_contra! hu
    have huZero : u = 0 := by omega
    rw [huZero, Nat.mul_zero] at htEq
    omega
  have huNeOne : u ≠ 1 := by
    intro hu
    rw [hu, Nat.mul_one] at htEq
    rcases hpCases with hp | hp <;> omega
  have huHi : u < 382 := by
    by_contra! hu
    have hCross : 191 * 382 ≤ t := htEq ▸ Nat.mul_le_mul hpLo hu
    omega
  obtain ⟨q, hqPrime, hqu⟩ := Nat.exists_prime_and_dvd huNeOne
  have hqDvd : q ∣ t := by rw [htEq]; exact hqu.mul_left p
  have hqLo := prime_lower hqPrime hqDvd
  have hqHi : q < 419 := (Nat.le_of_dvd huPos hqu).trans_lt (huHi.trans (by decide))
  have hqCases : q = 191 ∨ q = 193 := by
    rcases prime_between_191_and_419 ⟨q, hqHi⟩ hqPrime hqLo with h191 | h193 | hExcluded
    · exact Or.inl h191
    · exact Or.inr h193
    · exact (excluded_additional_half_exponent_divisors hProduct hS he4 hm4 hNo13 q hExcluded hqDvd).elim
  obtain ⟨k, huEq⟩ := hqu
  have hkPos : k ≠ 0 := by
    intro hk
    rw [hk, Nat.mul_zero] at huEq
    omega
  have hkOne : k = 1 := by
    by_contra hkNe
    have hCross : 382 ≤ u := huEq ▸ Nat.mul_le_mul hqLo (show 2 ≤ k by omega)
    omega
  have htProd : t = p * q := by rw [htEq, huEq, hkOne, Nat.mul_one]
  refine ⟨by omega, Or.inr ?_⟩
  rw [htProd]
  rcases hpCases with rfl | rfl <;> rcases hqCases with rfl | rfl <;> decide +kernel

/-- In each far profile, at most eighteen exteriors give this finite
classification of the composite eleven half-index. -/
theorem core45_far_eighteen_eleven_half_cases {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let t := n.factorization 11 / 2
    T.card ≤ 18 → 191 ≤ t ∧ (t.Prime ∨ t = 191 ^ 2 ∨ t = 191 * 193 ∨ t = 193 ^ 2) := by
  intro P T t hCount
  have heHi := core45_far_eighteen_eleven_exponent_lt_118488 h hS hm4 he4 hb hCore hAbsent hCount
  exact core45_eleven_half_cases_of_lt_122779 h hS hm4 he4 hb hCore (heHi.trans (by decide))

#print axioms core45_eleven_half_cases_of_lt_122779
#print axioms core45_far_eighteen_eleven_half_cases

end OMA.Erdos1052Z11FarEighteenElevenHalfCases
