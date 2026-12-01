import Erdos1052Z11NearEighteenExponentWindow
import Erdos1052Z11NearNormalizedSophieBlocks
import Erdos1052Z11NearSophieSuccessorRows
import Erdos1052Z11NearSophieGoldilocks
import Mathlib.Tactic.NormNum.Prime
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearBothBinaryBlocksOfWitnesses

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenExponentWindow (core45_near_eighteen_exponent_window)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NearSophieSuccessorRows
  (sophieSuccessorArithmeticCheck sophieSuccessorRowCheck sophieNormalizedBlock sophie_normalized_block_eq
    sophie_successor_checked_of_arithmetic sophie_successor_row_sound)
open OMA.Erdos1052Z11NearSophieGoldilocks
  (goldilocks goldilocks_prime goldilocks_dvd_minus_16193_successor)
open OMA.Erdos1052Z11NearEighteenSophieSupport
  (core45_near_large_binary_successor_no_small_prime core45_binary_successor_no_goldilocks)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option maxRecDepth 24000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 22000

private theorem near_binary_blocks_composite_of_signed_evidence {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let s := m / 2
    T.card ≤ 18 →
      ((∃ r, sophieSuccessorRowCheck s true r = true) ∨ ¬ (sophieNormalizedBlock s true).Prime) →
      (((∃ r, sophieSuccessorRowCheck s false r = true) ∨ ¬ (sophieNormalizedBlock s false).Prime) ∨
        s = 16193) →
      ∃ A D : ℕ, A * D = (2 ^ m + 1) / 5 ∧ 1 < A ∧ 1 < D ∧ ¬ A.Prime ∧ ¬ D.Prime := by
  intro P T m s hCount hPlus hMinus
  change m % 4 = 2 at hm4
  have hmLo : 5006 ≤ m := (core45_near_eighteen_exponent_window h hS hm4 he4 hb hCore hc hcD hCount).1
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have hsResid : s % 8 = 1 ∨ s % 8 = 3 :=
    core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  obtain ⟨hFactor, hALarge, hDLarge⟩ := normalized_sophie_blocks_large_product hsOdd hsLo
  rw [hmEq] at hFactor
  have hRaw : (2 ^ m + 1) / 5 ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hADvd : plusBlock s ∣ 2 ^ m + 1 :=
    (hFactor ▸ dvd_mul_right (plusBlock s) (minusBlock s)).trans hRaw
  have hDDvd : minusBlock s ∣ 2 ^ m + 1 :=
    (hFactor ▸ dvd_mul_left (minusBlock s) (plusBlock s)).trans hRaw
  have not_prime_of_evidence {sign : Bool}
      (hLarge : 10 ^ 45 < (if sign then plusBlock s else minusBlock s))
      (hDvd : (if sign then plusBlock s else minusBlock s) ∣ 2 ^ m + 1)
      (hEvidence : (∃ r, sophieSuccessorRowCheck s sign r = true) ∨
        ¬ (sophieNormalizedBlock s sign).Prime) :
      ¬ (if sign then plusBlock s else minusBlock s).Prime := by
    intro hPrime
    rcases hEvidence with ⟨r, hRow⟩ | hNonprime
    · obtain ⟨hrPrime, hrOdd, hrEleven, hrSmall, hrDvd⟩ := sophie_successor_row_sound hRow
      have hrTwo : r ≠ 2 := by have := Nat.odd_iff.mp hrOdd; omega
      rw [sophie_normalized_block_eq hsResid sign] at hrDvd
      exact core45_near_large_binary_successor_no_small_prime h hS hm4 he4 hb hCore hc hcD
        hPrime hLarge hDvd hrPrime hrTwo hrEleven hrSmall hrDvd
    · apply hNonprime
      rwa [sophie_normalized_block_eq hsResid sign]
  have hOne : (1 : ℕ) ≤ 10 ^ 45 := by decide
  refine ⟨plusBlock s, minusBlock s, hFactor, hOne.trans_lt hALarge, hOne.trans_lt hDLarge,
    not_prime_of_evidence (sign := true) hALarge hADvd hPlus, ?_⟩
  rcases hMinus with hEvidence | hGold
  · exact not_prime_of_evidence (sign := false) hDLarge hDDvd hEvidence
  · intro hPrime
    have hDvd : goldilocks ∣ minusBlock s + 1 := by
      rw [hGold, show minusBlock 16193 = sophieMinus 16193 by decide +kernel]
      exact goldilocks_dvd_minus_16193_successor
    exact core45_binary_successor_no_goldilocks h hS hm4 he4 hb hCore
      hPrime hDLarge hDDvd goldilocks_prime hDvd

/-- Witnesses for both signs force both normalized binary blocks to be composite. -/
theorem core45_near_both_binary_blocks_composite_of_witnesses {n b c rPlus rMinus : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    T.card ≤ 18 → sophieSuccessorRowCheck (m / 2) true rPlus = true →
      sophieSuccessorRowCheck (m / 2) false rMinus = true →
      ∃ A D : ℕ, A * D = (2 ^ m + 1) / 5 ∧ 1 < A ∧ 1 < D ∧ ¬ A.Prime ∧ ¬ D.Prime := by
  intro P T m hCount hPlus hMinus
  exact near_binary_blocks_composite_of_signed_evidence h hS hm4 he4 hb hCore hc hcD hCount
    (Or.inl ⟨rPlus, hPlus⟩) (Or.inl (Or.inl ⟨rMinus, hMinus⟩))

/-- At half-index 16193 the plus block uses 10242761 and the minus block uses
the Goldilocks prime as its forbidden successor divisor. -/
theorem core45_near_both_binary_blocks_composite_at_16193 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    T.card ≤ 18 → m / 2 = 16193 →
      ∃ A D : ℕ, A * D = (2 ^ m + 1) / 5 ∧ 1 < A ∧ 1 < D ∧ ¬ A.Prime ∧ ¬ D.Prime := by
  intro P T m hCount hIndex
  have hArithmetic : sophieSuccessorArithmeticCheck 16193 true 10242761 = true := by decide +kernel
  have hChecked : sophieSuccessorRowCheck (m / 2) true 10242761 = true := by
    rw [hIndex]
    exact sophie_successor_checked_of_arithmetic hArithmetic (by norm_num1)
  exact near_binary_blocks_composite_of_signed_evidence h hS hm4 he4 hb hCore hc hcD hCount
    (Or.inl ⟨10242761, hChecked⟩) (Or.inr hIndex)

/-- A checked successor for the opposite sign and a composite block at
the given sign make both normalized Sophie blocks composite. -/
theorem core45_near_both_binary_blocks_composite_of_witness_and_nonprime
    {n b c r : ℕ} {sign : Bool}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    T.card ≤ 18 → sophieSuccessorRowCheck (m / 2) (!sign) r = true →
      ¬ (sophieNormalizedBlock (m / 2) sign).Prime →
      ∃ A D : ℕ, A * D = (2 ^ m + 1) / 5 ∧ 1 < A ∧ 1 < D ∧ ¬ A.Prime ∧ ¬ D.Prime := by
  intro P T m hCount hRow hNonprime
  cases sign
  · exact near_binary_blocks_composite_of_signed_evidence h hS hm4 he4 hb hCore hc hcD hCount
      (Or.inl ⟨r, hRow⟩) (Or.inl (Or.inr hNonprime))
  · exact near_binary_blocks_composite_of_signed_evidence h hS hm4 he4 hb hCore hc hcD hCount
      (Or.inr hNonprime) (Or.inl (Or.inl ⟨r, hRow⟩))

#print axioms core45_near_both_binary_blocks_composite_of_witness_and_nonprime
#print axioms core45_near_both_binary_blocks_composite_of_witnesses
#print axioms core45_near_both_binary_blocks_composite_at_16193

end OMA.Erdos1052Z11NearBothBinaryBlocksOfWitnesses
