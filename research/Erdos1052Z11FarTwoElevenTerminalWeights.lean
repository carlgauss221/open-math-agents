import Erdos1052Z11TwoElevenTerminalWeightBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTwoElevenTerminalWeights

open OMA.Erdos1052Z11ElevenTerminalCorrection (terminal_eleven_correction_bound)
open private cast_eq_neg_one_of_dvd_succ cast_raw_seed_eq_one dvd_sub_one_of_cast_eq_one
  eleven_power_dvd_other_factor_succ combined_successor_powers_bound correction_with_other_successor
  from Erdos1052Z11TwoElevenTerminalWeightBound

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 50000

private theorem min_eleven_weight_le_67 {c y z e a b : ℕ}
    (hc : 1 < c) (hcCap : c ≤ 122 * 10 ^ 68)
    (hRaw : 1 + 11 ^ e = c * y * z) (haLe : a ≤ e)
    (ha : 11 ^ a ∣ y + 1) (hb : 11 ^ b ∣ z + 1) : min a b ≤ 67 := by
  let j := min a b
  let M : ℕ := 11 ^ j
  have hyNeg : (y : ZMod M) = -1 :=
    cast_eq_neg_one_of_dvd_succ ((pow_dvd_pow 11 (min_le_left a b)).trans ha)
  have hzNeg : (z : ZMod M) = -1 :=
    cast_eq_neg_one_of_dvd_succ ((pow_dvd_pow 11 (min_le_right a b)).trans hb)
  have hC : (c : ZMod M) = 1 := calc
    _ = (c : ZMod M) * (y : ZMod M) * (z : ZMod M) := by rw [hyNeg, hzNeg]; ring
    _ = _ := cast_raw_seed_eq_one hRaw (pow_dvd_pow 11 ((min_le_left a b).trans haLe))
  have hSize : M ≤ c - 1 :=
    Nat.le_of_dvd (by omega) (dvd_sub_one_of_cast_eq_one (by omega) hC)
  by_contra! hTooLarge
  have hPower : (11 : ℕ) ^ 68 ≤ M := Nat.pow_le_pow_right (by decide) hTooLarge
  exact (by decide +kernel : 122 * (10 : ℕ) ^ 68 < 11 ^ 68).not_ge
    ((hPower.trans hSize).trans ((Nat.sub_le _ _).trans hcCap))

private theorem scaled_eleven_exponent_le_734 {L e u v K : ℕ}
    (hL : 0 < L) (hLower : L * (11 : ℕ) ^ u ≤ 16 * 11 ^ e)
    (hMagnitude : (11 : ℕ) ^ e ≤ K * 11 ^ v * L) (hK : 16 * K ≤ 11 ^ 734) :
    u ≤ v + 734 := by
  have hBound : L * (11 : ℕ) ^ u ≤ L * 11 ^ (v + 734) := calc
    _ ≤ 16 * 11 ^ e := hLower
    _ ≤ 16 * (K * 11 ^ v * L) := Nat.mul_le_mul_left _ hMagnitude
    _ = L * (11 ^ v * (16 * K)) := by ac_rfl
    _ ≤ L * (11 ^ v * 11 ^ 734) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK)
    _ = _ := by rw [pow_add]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
    (Nat.le_of_mul_le_mul_left hBound hL)

/-- When the eleven seed has two large factors and one supplies a prime (s),
their three eleven weights have a joint bound in terms of the exponent. -/
theorem eleven_two_factor_terminal_weight_sum_le_2719 {e c y z s a b j Y : ℕ}
    (hc : 1 < c) (hcCap : c ≤ 122 * 10 ^ 68) (hzPos : 0 < z)
    (hzSmall : z < 10 ^ 1928)
    (hsPrime : s.Prime) (hs11 : s ≠ 11) (hsy : s < y) (hSupplier : s ∣ y + 1)
    (hRaw : 1 + 11 ^ e = c * y * z)
    (haLe : a ≤ e) (hbLe : b ≤ e) (hjLe : j ≤ e)
    (ha : 11 ^ a ∣ y + 1) (hb : 11 ^ b ∣ z + 1) (hj : 11 ^ j ∣ s + 1)
    (hSeed : 122 * Y = 1 + 11 ^ e) (hyY : y ∣ Y)
    (hMagnitude : (11 : ℕ) ^ e ≤ (11 ^ 355 * 2 ^ 1306) * 11 ^ (a + b) * (s + 1)) :
    a + b + j ≤ 2719 := by
  let K : ℕ := 11 ^ 355 * 2 ^ 1306
  have hK : 16 * K ≤ 11 ^ 734 := by decide +kernel
  have hsPos : 0 < s := hsPrime.pos
  have hyPos : 0 < y := hsPos.trans hsy
  have hePos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
  have hMin := min_eleven_weight_le_67 hc hcCap hRaw haLe ha hb
  have hEither : a ≤ 67 ∨ b ≤ 67 := by
    rcases le_total a b with h | h
    · exact Or.inl (by simpa only [min_eq_left h] using hMin)
    · exact Or.inr (by simpa only [min_eq_right h] using hMin)
  by_cases hbLow : b ≤ 801
  · have hAOther : 11 ^ a ∣ c * z + 1 := eleven_power_dvd_other_factor_succ hRaw haLe ha
    have hSCoprime : s.Coprime 11 := (Nat.coprime_primes hsPrime (by decide : Nat.Prime 11)).mpr hs11
    have hSJoint : s * (11 : ℕ) ^ a ∣ y + 1 :=
      (hSCoprime.pow_right _).mul_dvd_of_dvd_of_dvd hSupplier ha
    have hALower : (s + 1) * (11 : ℕ) ^ (a + a) ≤ 16 * 11 ^ e := by
      apply combined_successor_powers_bound (A := y) (D := c * z) hsPos
      · rw [hRaw]; ac_rfl
      · exact (Nat.le_of_dvd (Nat.succ_pos y) hSJoint).trans (by omega)
      · exact (Nat.le_of_dvd (Nat.succ_pos _) hAOther).trans
          (by have := Nat.mul_pos (by omega : 0 < c) hzPos; omega)
    have haRelative : a ≤ b + 734 := by
      have hExp := scaled_eleven_exponent_le_734 (Nat.succ_pos s) hALower hMagnitude hK
      omega
    have hAB : a + b ≤ 868 := by rcases hEither with hA | hB <;> omega
    let L := K * (11 : ℕ) ^ (a + b)
    have hL : 0 < L := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide))
    have hCorr : s * ((11 : ℕ) ^ j - 1) ≤ s * (8 * L) := calc
      _ ≤ 244 * Y := terminal_eleven_correction_bound hj hjLe hSeed hyY hsy hSupplier
      _ = 2 * (122 * Y) := by ring
      _ = 2 * (1 + 11 ^ e) := by rw [hSeed]
      _ ≤ 4 * 11 ^ e := by omega
      _ ≤ 4 * (L * (s + 1)) := Nat.mul_le_mul_left _ hMagnitude
      _ ≤ 4 * (L * (2 * s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
    have hJCap := Nat.le_of_mul_le_mul_left hCorr hsPos
    have hJPower : (11 : ℕ) ^ j ≤ 11 ^ (a + b + 734) := calc
      _ ≤ 16 * L := by omega
      _ = 11 ^ (a + b) * (16 * K) := by dsimp only [L]; ac_rfl
      _ ≤ 11 ^ (a + b) * 11 ^ 734 := Nat.mul_le_mul_left _ hK
      _ = _ := (pow_add _ _ _).symm
    have hjBound := (Nat.pow_le_pow_iff_right (by decide : 1 < (11 : ℕ))).mp hJPower
    omega
  · have haSmall : a ≤ 67 := hEither.resolve_right (by omega)
    let d := min b j
    obtain ⟨k, hk⟩ := hSupplier
    have hsD : s * (11 : ℕ) ^ d ≤ 2 * (c * y) :=
      correction_with_other_successor hc hRaw hk hsy hbLe hb hj
    have hzB : (11 : ℕ) ^ b ≤ 2 * z :=
      (Nat.le_of_dvd (Nat.succ_pos z) hb).trans (by omega)
    have hLower : (s + 1) * (11 : ℕ) ^ (d + b) ≤ 16 * 11 ^ e :=
      combined_successor_powers_bound hsPos hRaw.symm hsD hzB
    have hdBound : d ≤ a + 734 := by
      have hExp := scaled_eleven_exponent_le_734 (Nat.succ_pos s) hLower hMagnitude hK
      omega
    have hjSmall : j ≤ 801 := by
      by_contra! hjLarge
      have hLarge : 802 ≤ d := le_min (by omega) hjLarge
      omega
    have hbBound : b ≤ 1851 := by
      by_contra! hbLarge
      have hPow : (11 : ℕ) ^ 1852 ≤ 11 ^ b := Nat.pow_le_pow_right (by decide) hbLarge
      have hSize : (11 : ℕ) ^ b ≤ 10 ^ 1928 :=
        (Nat.le_of_dvd (Nat.succ_pos z) hb).trans (by omega)
      exact (by decide +kernel : (10 : ℕ) ^ 1928 < 11 ^ 1852).not_ge (hPow.trans hSize)
    omega

/-- The binary supplier consumes the second nonseed's binary weight. -/
theorem far_two_eleven_magnitude_of_joint_weight {m e A a b j wr ws r : ℕ}
    (hmBudget : m ≤ 1302 + wr + ws) (heBudget : e ≤ 355 + A + (a + b) + j)
    (hJoint : (2 : ℕ) ^ ws * 11 ^ A ≤ 2 ^ (m + 3))
    (hSuccess : (2 : ℕ) ^ wr * 11 ^ j ≤ r + 1) :
    (11 : ℕ) ^ e ≤ (11 ^ 355 * 2 ^ 1305) * 11 ^ (a + b) * (r + 1) := by
  have hA : (11 : ℕ) ^ A ≤ 2 ^ (1305 + wr) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos Nat.zero_lt_two : 0 < (2 : ℕ) ^ ws)
    calc
      _ ≤ 2 ^ (m + 3) := hJoint
      _ ≤ 2 ^ (ws + (1305 + wr)) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      _ = _ := pow_add _ _ _
  calc
    _ ≤ 11 ^ (355 + A + (a + b) + j) := Nat.pow_le_pow_right (by decide) heBudget
    _ = 11 ^ 355 * 11 ^ A * 11 ^ (a + b) * 11 ^ j := by rw [pow_add, pow_add, pow_add]
    _ ≤ 11 ^ 355 * 2 ^ (1305 + wr) * 11 ^ (a + b) * 11 ^ j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA))
    _ = (11 ^ 355 * 2 ^ 1305) * 11 ^ (a + b) * (2 ^ wr * 11 ^ j) := by
      rw [pow_add (2 : ℕ) 1305 wr]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hSuccess

/-- The terminal weights bound both the exponent and its power relative to the binary seed. -/
theorem far_two_eleven_bounds_of_terminal_weights {m e A a b j : ℕ}
    (hmHi : m ≤ 48358) (heBudget : e ≤ 355 + A + (a + b) + j)
    (hA : (11 : ℕ) ^ A ≤ 2 ^ (m + 4)) (hTerminal : a + b + j ≤ 2719) :
    e ≤ 17053 ∧ (11 : ℕ) ^ e ≤ 2 ^ (m + 4) * 11 ^ 3074 := by
  have hASize : A ≤ 13979 := by
    by_contra! hLarge
    have hUpper : (11 : ℕ) ^ A ≤ 2 ^ 48362 :=
      hA.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    have hLower : (11 : ℕ) ^ 13980 ≤ 11 ^ A := Nat.pow_le_pow_right (by decide) hLarge
    exact (by decide +kernel : (2 : ℕ) ^ 48362 < 11 ^ 13980).not_ge (hLower.trans hUpper)
  refine ⟨by omega, ?_⟩
  calc
    _ ≤ 11 ^ (A + (355 + a + b + j)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 11 ^ A * 11 ^ (355 + a + b + j) := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul hA (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms eleven_two_factor_terminal_weight_sum_le_2719
#print axioms far_two_eleven_magnitude_of_joint_weight
#print axioms far_two_eleven_bounds_of_terminal_weights

end OMA.Erdos1052Z11FarTwoElevenTerminalWeights
