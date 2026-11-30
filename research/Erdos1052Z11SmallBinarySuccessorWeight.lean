import Erdos1052Z11SixLargeSmallSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallBinarySuccessorWeight

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1300

private theorem multiplier_cap {k : ℕ} (hk : k ≤ 12) : 2 * 33 ^ k ≤ 3 * 32 ^ k := by
  interval_cases k <;> decide +kernel

private theorem small_binary_successor_weight_le {S : Finset ℕ} (hSize : S.card ≤ 12)
    (hProd : (∏ p ∈ S, p) ≤ 10 ^ 361) (hFloor : ∀ p ∈ S, 32 ≤ p) :
    (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1199 := by
  let A := ∏ p ∈ S, p
  let B := ∏ p ∈ S, (p + 1)
  have hProduct : 32 ^ S.card * B ≤ 33 ^ S.card * A := calc
    _ = ∏ p ∈ S, 32 * (p + 1) := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ ∏ p ∈ S, 33 * p := Finset.prod_le_prod (fun p _ => Nat.zero_le _) (fun p hp => by
      have hpFloor := hFloor p hp
      omega)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hScaled : 32 ^ S.card * (2 * B) ≤ 32 ^ S.card * (3 * A) := calc
    _ = 2 * (32 ^ S.card * B) := by ac_rfl
    _ ≤ 2 * (33 ^ S.card * A) := Nat.mul_le_mul_left 2 hProduct
    _ = (2 * 33 ^ S.card) * A := (Nat.mul_assoc _ _ _).symm
    _ ≤ (3 * 32 ^ S.card) * A := Nat.mul_le_mul_right A (multiplier_cap hSize)
    _ = _ := by ac_rfl
  have hRatio : 2 * B ≤ 3 * A :=
    Nat.le_of_mul_le_mul_left hScaled (Nat.pow_pos (by decide))
  have hUpper : 2 * B < 2 * 2 ^ 1200 :=
    hRatio.trans_lt ((Nat.mul_le_mul_left 3 hProd).trans_lt (by decide +kernel))
  have hPowDvd : (2 : ℕ) ^ (∑ p ∈ S, padicValNat 2 (p + 1)) ∣ B := by
    dsimp only [B]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pow_padicValNat_dvd
  have hBPos : 0 < B := Finset.prod_pos fun p _ => Nat.succ_pos p
  by_contra! hLarge
  have hPowBound : (2 : ℕ) ^ 1200 ≤ B :=
    (Nat.pow_le_pow_right Nat.zero_lt_two hLarge).trans (Nat.le_of_dvd hBPos hPowDvd)
  exact hUpper.not_ge (Nat.mul_le_mul_left 2 hPowBound)

/-- The product bound for the small exterior primes gives a bound of 1199
on the sum of the binary valuations of their successors. -/
theorem core45_small_binary_successor_weight_le_1199 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 18) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1199 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  change (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1199
  obtain ⟨hSize, hProd⟩ := core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hFloor (p : ℕ) (hp : p ∈ S) : 32 ≤ p := by
    obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1
    exact (by decide : 32 ≤ 25364273089539473407).trans
      (floor_and_cases_of_balance hP E hm4 he4 hb hCoreP p hpP hpOut).1
  exact small_binary_successor_weight_le hSize hProd hFloor

#print axioms core45_small_binary_successor_weight_le_1199

end OMA.Erdos1052Z11SmallBinarySuccessorWeight
