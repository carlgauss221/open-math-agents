import Erdos1052Z11Core45BinaryHalfPrimeDivisors
import Erdos1052Z11Core45ElevenIndicesBelow97

namespace OMA.Erdos1052Z11Core45SeedSmallOrders

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11Core45BinaryHalfPrimeDivisors (core45_binary_half_prime_ge_1213)
open OMA.Erdos1052Z11Core45ElevenIndicesBelow97 (core45_eleven_not_dvd_of_witness)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

/-- An odd prime less than 1213 cannot divide the binary exponent in either core. -/
theorem binary_small_prime_not_dvd {n b q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqLt : q < 1213) :
    ¬ q ∣ padicValNat 2 n := by
  intro hqd
  have hm : 2 * (padicValNat 2 n / 2) = padicValNat 2 n := by omega
  have hd : q ∣ 2 * (padicValNat 2 n / 2) := by rwa [hm]
  rcases hq.dvd_mul.mp hd with htwo | hhalf
  · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp htwo)
  · exact hqLt.not_ge (core45_binary_half_prime_ge_1213 h hS hm4 he4 hb hCore hq hhalf)

/-- These three small indices of the eleven seed force a prime outside the
core and below the exterior cutoff. -/
theorem eleven_small_orders_not_dvd {n b j : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hj : j ∈ ({3, 7, 19} : Finset ℕ)) : ¬ j ∣ n.factorization 11 := by
  have hWitness : ∀ j ∈ ({3, 7, 19} : Finset ℕ),
      Odd j ∧ ∃ d ∈ ({13, 29, 1990415149} : Finset ℕ),
        1 < d ∧ d < 25364273089539473407 ∧ ¬ 2 ∣ d ∧ ¬ 11 ∣ d ∧
        d ∣ 11 ^ (2 * j) + 1 ∧
        ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, ¬ p ∣ d := by
    decide +kernel
  obtain ⟨hjOdd, d, _, hd, hdSmall, hd2, hd11, hdSeed, hdNo⟩ := hWitness j hj
  exact core45_eleven_not_dvd_of_witness h hS hm4 he4 hb hCore hjOdd hd hdSmall hd2 hd11
    hdSeed (hdNo b hb)

/-- The binary seed contains 5 in the exponent class under consideration. -/
theorem five_dvd_binary_seed {m : ℕ} (hm4 : m % 4 = 2) : 5 ∣ 2 ^ m + 1 :=
  (by decide : 5 ∣ (2 : ℕ) ^ (2 * 1) + 1).trans
    (pow_add_one_dvd_of_odd_index hm4 (by decide : Odd 1) (one_dvd _))

/-- The odd part of the eleven seed contains 61. -/
theorem sixtyone_dvd_odd_eleven_seed {e : ℕ} (he4 : e % 4 = 2) :
    61 ∣ (1 + 11 ^ e) / 2 := by
  have h122 : 122 ∣ 11 ^ e + 1 :=
    (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (2 : ℕ))
  change 122 ∣ 2 * ((1 + 11 ^ e) / 2)
  have hEven : 2 ∣ (1 + 11 ^ e : ℕ) :=
    (by decide : 2 ∣ 122).trans (by simpa only [Nat.add_comm] using h122)
  rw [Nat.mul_div_cancel' hEven]
  simpa only [Nat.add_comm] using h122

end OMA.Erdos1052Z11Core45SeedSmallOrders
