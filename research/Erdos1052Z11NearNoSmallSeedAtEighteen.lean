import Erdos1052Z11NearLastSmallSeedClosureOfRows
import Erdos1052Z11NearLastSmallLowJ0
import Erdos1052Z11NearLastSmallLowJ2
import Erdos1052Z11NearLastSmallLowJ4
import Erdos1052Z11NearLastSmallMiddlePowers
import Erdos1052Z11NearLastSmallHighPowers
import Erdos1052Z11NearSevenLargeAtEighteen

namespace OMA.Erdos1052Z11NearNoSmallSeedAtEighteen

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSevenLargeAtEighteen (core45_near_seven_large_at_eighteen)
open OMA.Erdos1052Z11NearLastSmallSeedClosureOfRows
  (core45_near_small_avoid_both_seeds_of_last_rows)
open OMA.Erdos1052Z11NearLastSmallCompositeRows (LastSmallPrimeRows prime_rows_of_checked)
open OMA.Erdos1052Z11NearLastSmallLowJ0 (near_last_small_low_0_prime_rows)
open OMA.Erdos1052Z11NearLastSmallLowJ2 (near_last_small_low_2_prime_rows)
open OMA.Erdos1052Z11NearLastSmallLowJ4 (near_last_small_low_4_checked)
open OMA.Erdos1052Z11NearLastSmallOddPowers (near_last_small_seed_rows_of_odd_power)
open OMA.Erdos1052Z11NearLastSmallMiddlePowers (near_last_small_seed_rows_checked_middle)
open OMA.Erdos1052Z11NearLastSmallHighPowers (near_last_small_high_powers_checked)

private theorem last_rows_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    ∀ j ≤ 42, LastSmallPrimeRows b c j := by
  intro j hj
  by_cases ho : Odd j
  · exact prime_rows_of_checked (near_last_small_seed_rows_of_odd_power hb hc ho)
  by_cases hjLo : j < 6
  · have he : j % 2 = 0 := by
      have hh : j % 2 ≠ 1 := fun h => ho (Nat.odd_iff.mpr h)
      omega
    have hCases : j = 0 ∨ j = 2 ∨ j = 4 := by omega
    rcases hCases with rfl | rfl | rfl
    · exact near_last_small_low_0_prime_rows hb hc
    · exact near_last_small_low_2_prime_rows hb hc
    · exact prime_rows_of_checked (near_last_small_low_4_checked hb hc)
  by_cases hjHi : 25 ≤ j
  · exact prime_rows_of_checked (near_last_small_high_powers_checked hb hc hjHi hj)
  exact prime_rows_of_checked (near_last_small_seed_rows_checked_middle hb hc (by omega) (by omega))

/-- Every exterior prime factor of either raw seed exceeds the large-prime cutoff
in all four close profiles with at most eighteen simple exteriors. -/
theorem core45_near_small_avoid_both_seeds_at_eighteen {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → ∀ p ∈ S, (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e) := by
  intro P T S m e hCount
  have hG := core45_near_seven_large_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  exact core45_near_small_avoid_both_seeds_of_last_rows h hS hm4 he4 hb hCore hc hcD
    (last_rows_checked hb hc) hCount hG

#print axioms core45_near_small_avoid_both_seeds_at_eighteen

end OMA.Erdos1052Z11NearNoSmallSeedAtEighteen
