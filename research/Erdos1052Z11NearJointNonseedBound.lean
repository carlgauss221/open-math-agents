import Erdos1052Z11FarElevenWeightBudget

namespace OMA.Erdos1052Z11NearJointNonseedBound

open scoped BigOperators
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1800

private def elevenWeight (p : ℕ) : ℕ := padicValNat 11 (p + 1)

/-- The ten-prime prefix has a bounded eleven valuation. -/
theorem eleven_ten_prefix_weight_le_259 {U : Finset ℕ} (hCard : U.card = 10)
    (hPos : ∀ p ∈ U, 0 < p) (hProd : (∏ p ∈ U, p) ≤ 10 ^ 266) :
    (∑ p ∈ U, elevenWeight p) ≤ 259 := by
  have hDvd : (11 : ℕ) ^ (∑ p ∈ U, elevenWeight p) ∣ ∏ p ∈ U, (p + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_padicValNat_dvd
  have hSuccessor : (∏ p ∈ U, (p + 1)) < (11 : ℕ) ^ 260 := calc
    _ ≤ ∏ p ∈ U, 2 * p :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => by
        have hpPos := hPos p hp
        omega
    _ = (2 : ℕ) ^ 10 * (∏ p ∈ U, p) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hCard]
    _ ≤ 2 ^ 10 * 10 ^ 266 := Nat.mul_le_mul_left _ hProd
    _ < _ := by decide +kernel
  have hPower := (Nat.le_of_dvd (Finset.prod_pos fun p _ => Nat.succ_pos p) hDvd).trans_lt hSuccessor
  have hWeight := (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp hPower
  omega

/-- A small valuation at one Sophie representative leaves almost all of the
eleven exponent in the successor of the nonseed prime. -/
theorem near_five_joint_nonseed_bound {s e r u v k : ℕ} (hs : 2503 ≤ s) (he : 750 ≤ e)
    (hVal : e = elevenWeight r + (elevenWeight u + elevenWeight v) + k)
    (hk : k ≤ 602) (hTwo : (2 : ℕ) ^ (2 * s - 1227) ∣ r + 1)
    (hu : u ≤ 2 ^ (s + 1)) (hv : v ≤ 2 ^ (s + 1))
    (hSophie : elevenWeight u ≤ 512 ∨ elevenWeight v ≤ 512) :
    (11 : ℕ) ^ (e - 750) ≤ r + 1 := by
  have hWeight (p : ℕ) (hp : p ≤ 2 ^ (s + 1)) : (11 : ℕ) ^ elevenWeight p ≤ 2 ^ (s + 2) := by
    have hPower : 11 ^ elevenWeight p ≤ p + 1 :=
      Nat.le_of_dvd (Nat.succ_pos p) pow_padicValNat_dvd
    have hPos : 0 < (2 : ℕ) ^ (s + 1) := Nat.pow_pos Nat.zero_lt_two
    rw [show s + 2 = s + 1 + 1 by omega, pow_succ]
    omega
  have hBinary : (11 : ℕ) ^ (elevenWeight u + elevenWeight v) ≤ 11 ^ 512 * 2 ^ (s + 2) := by
    rw [pow_add]
    rcases hSophie with huWeight | hvWeight
    · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) huWeight) (hWeight v hv)
    · rw [Nat.mul_comm (11 ^ elevenWeight u)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hvWeight) (hWeight u hu)
  have hScale : (11 : ℕ) ^ 368 * 2 ^ (s + 2) ≤ 2 ^ (2 * s - 1227) := calc
    _ ≤ (2 : ℕ) ^ (s - 1229) * 2 ^ (s + 2) := Nat.mul_le_mul_right _
      ((by decide +kernel : (11 : ℕ) ^ 368 ≤ 2 ^ 1274).trans
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
    _ = _ := by rw [← pow_add]; congr 1; omega
  have hJoint : (11 : ℕ) ^ elevenWeight r * (11 ^ 368 * 2 ^ (s + 2)) ≤ r + 1 := by
    have hCop : Nat.Coprime ((11 : ℕ) ^ elevenWeight r) ((2 : ℕ) ^ (2 * s - 1227)) :=
      (by decide : Nat.Coprime 11 2).pow _ _
    exact (Nat.mul_le_mul_left _ hScale).trans
      (Nat.le_of_dvd (Nat.succ_pos r) (hCop.mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd hTwo))
  have hPower : (11 : ℕ) ^ e ≤ 11 ^ 750 * (r + 1) := calc
    _ = (11 : ℕ) ^ elevenWeight r * 11 ^ (elevenWeight u + elevenWeight v) * 11 ^ k := by
      rw [← pow_add, ← pow_add, ← hVal]
    _ ≤ 11 ^ elevenWeight r * (11 ^ 512 * 2 ^ (s + 2)) * 11 ^ 602 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hBinary) (Nat.pow_le_pow_right (by decide) hk)
    _ = (11 : ℕ) ^ (512 + 602) * (11 ^ elevenWeight r * 2 ^ (s + 2)) := by
      rw [pow_add]; ac_rfl
    _ ≤ (11 : ℕ) ^ (750 + 368) * (11 ^ elevenWeight r * 2 ^ (s + 2)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))
    _ = 11 ^ 750 * (11 ^ elevenWeight r * (11 ^ 368 * 2 ^ (s + 2))) := by
      rw [pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hJoint
  rw [show e = 750 + (e - 750) by omega, pow_add] at hPower
  exact Nat.le_of_mul_le_mul_left hPower (Nat.pow_pos (by decide))

#print axioms eleven_ten_prefix_weight_le_259
#print axioms near_five_joint_nonseed_bound

end OMA.Erdos1052Z11NearJointNonseedBound
