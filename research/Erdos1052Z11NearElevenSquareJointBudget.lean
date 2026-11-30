import Erdos1052Z11FarElevenWeightBudget

namespace OMA.Erdos1052Z11NearElevenSquareJointBudget

open scoped BigOperators

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2800

/-- A product bound for the eleven-prime prefix gives its successor budget. -/
theorem eleven_prefix_weight_le_327 {U : Finset ℕ} (hCard : U.card = 11)
    (hPos : ∀ p ∈ U, 0 < p) (hProd : (∏ p ∈ U, p) ≤ 10 ^ 337) :
    (∑ p ∈ U, padicValNat 11 (p + 1)) ≤ 327 := by
  have hDvd : (11 : ℕ) ^ (∑ p ∈ U, padicValNat 11 (p + 1)) ∣ ∏ p ∈ U, (p + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_padicValNat_dvd
  have hSuccessor : (∏ p ∈ U, (p + 1)) < (11 : ℕ) ^ 328 := calc
    _ ≤ ∏ p ∈ U, 2 * p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => by
      have hpPos := hPos p hp
      omega
    _ = (2 : ℕ) ^ 11 * (∏ p ∈ U, p) := by rw [Finset.prod_mul_distrib, Finset.prod_const, hCard]
    _ ≤ 2 ^ 11 * 10 ^ 337 := Nat.mul_le_mul_left _ hProd
    _ < _ := by decide +kernel
  have hPower := (Nat.le_of_dvd (Finset.prod_pos fun p _ => Nat.succ_pos p) hDvd).trans_lt hSuccessor
  have hWeight := (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp hPower
  omega

/-- The binary power in the successor absorbs the amount of the eleven
power accounted for by the other primes. -/
theorem joint_eleven_successor_lower {e r k b c d w : ℕ} (he : b ≤ e)
    (hSum : e = padicValNat 11 (r + 1) + k)
    (hOther : (11 : ℕ) ^ k ≤ 11 ^ (c + b) * 2 ^ d)
    (hScale : (11 : ℕ) ^ c * 2 ^ d ≤ 2 ^ w) (hTwo : (2 : ℕ) ^ w ∣ r + 1) :
    (11 : ℕ) ^ (e - b) ≤ r + 1 := by
  let g := padicValNat 11 (r + 1)
  have hCop : Nat.Coprime ((11 : ℕ) ^ g) ((2 : ℕ) ^ w) :=
    (by decide : Nat.Coprime 11 2).pow _ _
  have hPower : (11 : ℕ) ^ g * (11 ^ c * 2 ^ d) ≤ r + 1 :=
    (Nat.mul_le_mul_left _ hScale).trans (Nat.le_of_dvd (Nat.succ_pos r)
      (hCop.mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd hTwo))
  change e = g + k at hSum
  have hBound : (11 : ℕ) ^ e ≤ 11 ^ b * (r + 1) := calc
    _ = (11 : ℕ) ^ g * 11 ^ k := by rw [← pow_add, ← hSum]
    _ ≤ 11 ^ g * (11 ^ (c + b) * 2 ^ d) := Nat.mul_le_mul_left _ hOther
    _ = 11 ^ b * (11 ^ g * (11 ^ c * 2 ^ d)) := by rw [pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hPower
  rw [show e = b + (e - b) by omega, pow_add] at hBound
  exact Nat.le_of_mul_le_mul_left hBound (Nat.pow_pos (by decide))

/-- When one Sophie successor has small eleven valuation, the other only
contributes its own size to the product of their eleven powers. -/
theorem two_sophie_successor_powers_le {s u v : ℕ}
    (hu : u ≤ 2 ^ (s + 1)) (hv : v ≤ 2 ^ (s + 1))
    (hSmall : padicValNat 11 (u + 1) ≤ 648 ∨ padicValNat 11 (v + 1) ≤ 648) :
    (11 : ℕ) ^ (padicValNat 11 (u + 1) + padicValNat 11 (v + 1)) ≤ 11 ^ 648 * 2 ^ (s + 2) := by
  have weight_le (p : ℕ) (hp : p ≤ 2 ^ (s + 1)) : (11 : ℕ) ^ padicValNat 11 (p + 1) ≤ 2 ^ (s + 2) := by
    have hPower : 11 ^ padicValNat 11 (p + 1) ≤ p + 1 :=
      Nat.le_of_dvd (Nat.succ_pos p) pow_padicValNat_dvd
    have hPos : 0 < (2 : ℕ) ^ (s + 1) := Nat.pow_pos Nat.zero_lt_two
    rw [show s + 2 = s + 1 + 1 by omega, pow_succ]
    omega
  rw [pow_add]
  rcases hSmall with hLow | hLow
  · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hLow) (weight_le v hv)
  · rw [Nat.mul_comm (11 ^ padicValNat 11 (u + 1))]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hLow) (weight_le u hu)

#print axioms eleven_prefix_weight_le_327
#print axioms joint_eleven_successor_lower
#print axioms two_sophie_successor_powers_le

end OMA.Erdos1052Z11NearElevenSquareJointBudget
