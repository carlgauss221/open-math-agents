import Erdos1052Z11SixExteriorPrimesAfterCore45
import Erdos1052Z11NearExteriorGapData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourExteriorPrimesAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11OddSupportAndSecondExterior (card_odd_of_balance)
open OMA.Erdos1052Z11OutsideCountLowerBinary (binary_ge_core_add_card)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts core_products_eq gapHolds)
open OMA.Erdos1052Z11SingleExteriorGap (rational_gap_of_integer_check no_single_exterior_of_gap)
open OMA.Erdos1052Z11NearExteriorGapData (near_gap_check near_core_twopow_dvd near_core_data)
open OMA.Erdos1052Z11SixExteriorPrimesAfterCore45 (six_exterior_primes)
open private W from Erdos1052Z11Without240283
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 14000
set_option maxHeartbeats 4500000

/-- A close prime cannot be followed by only one exterior divisor. -/
theorem near_count_of_balance {m e b c : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hc : c ∈ closePrimes) (hcP : c ∈ P) :
    4 ≤ (P \ coreWith2179742219647188991 b).card ∧ 414 ≤ m := by
  let C := coreWith2179742219647188991 b
  let D := insert c C
  have hcOut : c ∉ C := (near_core_data hb hc).1
  have hDP : D ⊆ P := Finset.insert_subset hcP hCore
  have hCdata : ∀ b ∈ partners, (coreWith2179742219647188991 b).card = 45 := by decide +kernel
  have hCsize : C.card = 45 := hCdata b hb
  have hDsize : D.card = C.card + 1 := Finset.card_insert_of_notMem hcOut
  have hCountC : (P \ C).card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCore
  have hCountD : (P \ D).card + D.card = P.card := Finset.card_sdiff_add_card_eq_card hDP
  have hPos : 0 < (P \ C).card := Finset.card_pos.mpr ⟨c, Finset.mem_sdiff.mpr ⟨hcP, hcOut⟩⟩
  have hOdd : P.card % 2 = 1 := card_odd_of_balance hP E hm4 he4
  have hFour : 4 ≤ (P \ C).card := by
    by_contra! hLess
    have hOne : (P \ D).card = 1 := by omega
    obtain ⟨s, hSingle⟩ := Finset.card_eq_one.mp hOne
    let A := (coreProducts b).1 * (c + 1)
    let B := (coreProducts b).2 * c
    have hA : A = ∏ r ∈ D, (r + 1) := by
      change (coreProducts b).1 * (c + 1) = ∏ r ∈ insert c C, (r + 1)
      rw [core_products_eq hb, Finset.prod_insert hcOut]
      ac_rfl
    have hB : B = ∏ r ∈ D, r := by
      change (coreProducts b).2 * c = ∏ r ∈ insert c C, r
      rw [core_products_eq hb, Finset.prod_insert hcOut]
      ac_rfl
    have hBPos : 0 < B := by
      rw [hB]
      exact Finset.prod_pos fun r hr => (hP r (hDP hr)).1.pos
    have hWeight : (∏ r ∈ D, W r) = (A : ℚ) / B := by
      rw [hA, hB, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro r hr
      have hrPos : (0 : ℚ) < r := by exact_mod_cast (hP r (hDP hr)).1.pos
      unfold W
      push_cast
      field_simp
    obtain ⟨hK, hLow, hHigh⟩ :=
      rational_gap_of_integer_check hBPos (show gapHolds A B from near_gap_check hb hc)
    rw [← hWeight] at hLow hHigh
    obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCore
    exact no_single_exterior_of_gap hP E hDP hm he hSingle hK hLow hHigh
  have hV2 : 409 + (P \ D).card ≤ m :=
    binary_ge_core_add_card hP E hm4 he4 hDP (near_core_twopow_dvd hb hc)
  exact ⟨hFour, by omega⟩

/-- The presence of either close prime forces at least four exterior simple primes. -/
theorem near_exterior_primes {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    4 ≤ (P \ coreWith2179742219647188991 b).card ∧ 414 ≤ padicValNat 2 n := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  exact near_count_of_balance hP E hm4 he4 hb hCoreP hc hcP

/-- Each 45-prime core requires at least four exterior simple primes. -/
theorem four_exterior_primes {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    4 ≤ (P \ coreWith2179742219647188991 b).card := by
  by_cases hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n
  · exact (by decide : 4 ≤ 6).trans (six_exterior_primes h hS hm4 he4 hb hCore hAbsent).1
  · push Not at hAbsent
    obtain ⟨c, hc, hcD⟩ := hAbsent
    exact (near_exterior_primes h hS hm4 he4 hb hCore hc hcD).1

end OMA.Erdos1052Z11FourExteriorPrimesAfterCore45
