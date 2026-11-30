import Erdos1052Z11ExactBalanceValuations
import Erdos1052Z11TwelveValuationWindows
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarElevenWeightBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExactBalanceValuations (exact_of_balance)
open private core_eleven_sum_le from Erdos1052Z11TwelveValuationWindows

private theorem eleven_successor_factorization (S : Finset ℕ) :
    (∏ p ∈ S, (p + 1)).factorization 11 = ∑ p ∈ S, padicValNat 11 (p + 1) := by
  have hPrime : Nat.Prime 11 := by decide
  simpa only [Nat.factorization_def _ hPrime] using
    (show (∏ p ∈ S, (p + 1)).factorization 11 = ∑ p ∈ S, (p + 1).factorization 11 from
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p))

/-- The balance assigns the entire eleven exponent to successors of the simple primes. -/
theorem core45_eleven_weight_eq {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) :
    e = ∑ p ∈ P, padicValNat 11 (p + 1) :=
  (exact_of_balance hP E hm4 he4).2.symm.trans (eleven_successor_factorization P)

/-- The two prescribed cores fit within the eleven valuation budget of eighty. -/
theorem core45_eleven_successor_weight_le {b : ℕ} (hb : b ∈ partners) :
    (∑ p ∈ coreWith2179742219647188991 b, padicValNat 11 (p + 1)) ≤ 80 :=
  (core_eleven_sum_le hb).trans (by decide)

/-- The certified product bound on eleven small exteriors bounds their eleven valuation. -/
theorem eleven_prefix_weight_le_295 {U : Finset ℕ} (hUCard : U.card = 11)
    (hPositive : ∀ p ∈ U, 0 < p) (hUProd : (∏ p ∈ U, p) ≤ 10 ^ 304) :
    (∑ p ∈ U, padicValNat 11 (p + 1)) ≤ 295 := by
  have hPrime : Nat.Prime 11 := by decide
  have hSuccessorsPos : 0 < ∏ p ∈ U, (p + 1) :=
    Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSuccessors : (∏ p ∈ U, (p + 1)) < 11 ^ 296 := calc
    _ ≤ ∏ p ∈ U, 2 * p :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => by
        have hpPos := hPositive p hp
        omega
    _ = (2 : ℕ) ^ 11 * ∏ p ∈ U, p := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hUCard]
    _ ≤ (2 : ℕ) ^ 11 * 10 ^ 304 := Nat.mul_le_mul_left _ hUProd
    _ < 11 ^ 296 := by decide +kernel
  apply Nat.le_of_not_gt
  intro hHi
  have hVal : 296 ≤ (∏ p ∈ U, (p + 1)).factorization 11 := by
    rw [eleven_successor_factorization]
    exact Nat.succ_le_of_lt hHi
  exact hSuccessors.not_ge (Nat.le_of_dvd hSuccessorsPos
    ((hPrime.pow_dvd_iff_le_factorization hSuccessorsPos.ne').mpr hVal))

#print axioms core45_eleven_weight_eq
#print axioms core45_eleven_successor_weight_le
#print axioms eleven_prefix_weight_le_295

end OMA.Erdos1052Z11FarElevenWeightBudget
