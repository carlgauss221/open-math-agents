import Erdos1052Z11ElevenTerminalCorrection
import Mathlib.Data.ZMod.Basic

namespace OMA.Erdos1052Z11TwoElevenTerminalWeightBound

open OMA.Erdos1052Z11ElevenTerminalCorrection (terminal_eleven_correction_bound)

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2000

private theorem cast_eq_neg_one_of_dvd_succ {M x : ℕ} (h : M ∣ x + 1) :
    (x : ZMod M) = -1 := by
  have hZero : (x : ZMod M) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (x + 1) M).mpr h
  calc
    _ = (x : ZMod M) + 1 - 1 := by ring
    _ = _ := by rw [hZero, zero_sub]

private theorem cast_raw_seed_eq_one {M e c y z : ℕ}
    (hRaw : 1 + 11 ^ e = c * y * z) (hM : M ∣ (11 : ℕ) ^ e) :
    (c : ZMod M) * (y : ZMod M) * (z : ZMod M) = 1 := by
  have hZero : (((11 : ℕ) ^ e : ℕ) : ZMod M) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hM
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hZero, add_zero] using
    congrArg (fun t : ℕ => (t : ZMod M)) hRaw.symm

private theorem dvd_sub_one_of_cast_eq_one {M x : ℕ}
    (hx : 1 ≤ x) (hCast : (x : ZMod M) = 1) : M ∣ x - 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub hx, Nat.cast_one, hCast, sub_self]

private theorem min_eleven_weight_le_348 {c y z e a b : ℕ}
    (hc : 1 < c) (hcCap : c ≤ 122 * 10 ^ 361)
    (hRaw : 1 + 11 ^ e = c * y * z) (haLe : a ≤ e)
    (ha : 11 ^ a ∣ y + 1) (hb : 11 ^ b ∣ z + 1) : min a b ≤ 348 := by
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
  have hPower : (11 : ℕ) ^ 349 ≤ M := Nat.pow_le_pow_right (by decide) hTooLarge
  exact (by decide +kernel : 122 * (10 : ℕ) ^ 361 < 11 ^ 349).not_ge
    ((hPower.trans hSize).trans ((Nat.sub_le _ _).trans hcCap))

private theorem eleven_power_dvd_other_factor_succ {c y z e a : ℕ}
    (hRaw : 1 + 11 ^ e = c * y * z) (haLe : a ≤ e)
    (ha : 11 ^ a ∣ y + 1) : 11 ^ a ∣ c * z + 1 := by
  have hSum : (c * z) * (y + 1) = 11 ^ e + (c * z + 1) := calc
    _ = (c * y * z) + c * z := by ring
    _ = _ := by rw [← hRaw]; ac_rfl
  apply (Nat.dvd_add_right (pow_dvd_pow 11 haLe)).mp
  rw [← hSum]
  exact dvd_mul_of_dvd_right ha _

private theorem combined_successor_powers_bound {s e u v A D : ℕ}
    (hs : 0 < s) (hProduct : A * D = 1 + 11 ^ e)
    (hFirst : s * 11 ^ u ≤ 2 * A) (hSecond : 11 ^ v ≤ 2 * D) :
    (s + 1) * (11 : ℕ) ^ (u + v) ≤ 16 * 11 ^ e := by
  have hePos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
  calc
    _ ≤ (2 * s) * (11 : ℕ) ^ (u + v) := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * ((s * 11 ^ u) * 11 ^ v) := by rw [pow_add]; ac_rfl
    _ ≤ 2 * ((2 * A) * (2 * D)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hFirst hSecond)
    _ = 8 * (A * D) := by ring
    _ = 8 * (1 + 11 ^ e) := by rw [hProduct]
    _ ≤ _ := by omega

private theorem scaled_eleven_exponent_le {L e u v K : ℕ}
    (hL : 0 < L) (hLower : L * (11 : ℕ) ^ u ≤ 16 * 11 ^ e)
    (hMagnitude : (11 : ℕ) ^ e ≤ K * 11 ^ v * L) (hK : 16 * K ≤ 11 ^ 840) :
    u ≤ v + 840 := by
  have hBound : L * (11 : ℕ) ^ u ≤ L * 11 ^ (v + 840) := calc
    _ ≤ 16 * 11 ^ e := hLower
    _ ≤ 16 * (K * 11 ^ v * L) := Nat.mul_le_mul_left _ hMagnitude
    _ = L * (11 ^ v * (16 * K)) := by ac_rfl
    _ ≤ L * (11 ^ v * 11 ^ 840) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK)
    _ = _ := by rw [pow_add]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
    (Nat.le_of_mul_le_mul_left hBound hL)

private theorem correction_with_other_successor {s y z c k e j b : ℕ}
    (hc : 1 < c) (hRaw : 1 + 11 ^ e = c * y * z) (hy : y + 1 = s * k)
    (hsy : s < y) (hbLe : b ≤ e) (hb : 11 ^ b ∣ z + 1) (hj : 11 ^ j ∣ s + 1) :
    s * (11 : ℕ) ^ min b j ≤ 2 * (c * y) := by
  let d := min b j
  let M : ℕ := 11 ^ d
  have hsNeg : (s : ZMod M) = -1 :=
    cast_eq_neg_one_of_dvd_succ ((pow_dvd_pow 11 (min_le_right b j)).trans hj)
  have hzNeg : (z : ZMod M) = -1 :=
    cast_eq_neg_one_of_dvd_succ ((pow_dvd_pow 11 (min_le_left b j)).trans hb)
  have hyRel : (y : ZMod M) + 1 = (s : ZMod M) * (k : ZMod M) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
      congrArg (fun t : ℕ => (t : ZMod M)) hy
  have hyNeg : (y : ZMod M) = -((k : ZMod M) + 1) := calc
    _ = (y : ZMod M) + 1 - 1 := by ring
    _ = _ := by rw [hyRel, hsNeg]; ring
  have hCast : ((c * (k + 1) : ℕ) : ZMod M) = 1 := calc
    _ = (c : ZMod M) * (y : ZMod M) * (z : ZMod M) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hyNeg, hzNeg]
      ring
    _ = _ := cast_raw_seed_eq_one hRaw (pow_dvd_pow 11 ((min_le_left b j).trans hbLe))
  have hPos : 1 < c * (k + 1) := hc.trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  have hDvd : M ∣ c * (k + 1) - 1 := dvd_sub_one_of_cast_eq_one hPos.le hCast
  calc
    _ ≤ s * (c * (k + 1) - 1) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hDvd)
    _ ≤ s * (c * (k + 1)) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = c * (y + 1 + s) := by rw [hy]; ring
    _ ≤ c * (2 * y) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- When the eleven seed has two large factors and one supplies a prime (s),
their three eleven weights have a joint bound in terms of the exponent. -/
theorem eleven_two_factor_terminal_weight_sum_le {e c y z s a b j Y : ℕ}
    (hc : 1 < c) (hcCap : c ≤ 122 * 10 ^ 361) (hzPos : 0 < z)
    (hsPrime : s.Prime) (hs11 : s ≠ 11) (hsy : s < y) (hSupplier : s ∣ y + 1)
    (hRaw : 1 + 11 ^ e = c * y * z)
    (haLe : a ≤ e) (hbLe : b ≤ e) (hjLe : j ≤ e)
    (ha : 11 ^ a ∣ y + 1) (hb : 11 ^ b ∣ z + 1) (hj : 11 ^ j ∣ s + 1)
    (hSeed : 122 * Y = 1 + 11 ^ e) (hyY : y ∣ Y)
    (hMagnitude : (11 : ℕ) ^ e ≤ (11 ^ 430 * 2 ^ 1411) * 11 ^ (a + b) * (s + 1)) :
    a + b + j ≤ max 3912 (1536 + e / 2) := by
  let K : ℕ := 11 ^ 430 * 2 ^ 1411
  have hK : 16 * K ≤ 11 ^ 840 := by decide +kernel
  have hsPos : 0 < s := hsPrime.pos
  have hyPos : 0 < y := hsPos.trans hsy
  have hePos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
  have hMin := min_eleven_weight_le_348 hc hcCap hRaw haLe ha hb
  have hEither : a ≤ 348 ∨ b ≤ 348 := by
    rcases le_total a b with h | h
    · exact Or.inl (by simpa only [min_eq_left h] using hMin)
    · exact Or.inr (by simpa only [min_eq_right h] using hMin)
  by_cases hbLow : b ≤ 1188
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
    have haRelative : a ≤ b + 840 := by
      have hExp := scaled_eleven_exponent_le (Nat.succ_pos s) hALower hMagnitude hK
      omega
    have hAB : a + b ≤ 1536 := by rcases hEither with hA | hB <;> omega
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
    have hJPower : (11 : ℕ) ^ j ≤ 11 ^ (a + b + 840) := calc
      _ ≤ 16 * L := by omega
      _ = 11 ^ (a + b) * (16 * K) := by dsimp only [L]; ac_rfl
      _ ≤ 11 ^ (a + b) * 11 ^ 840 := Nat.mul_le_mul_left _ hK
      _ = _ := (pow_add _ _ _).symm
    have hjBound := (Nat.pow_le_pow_iff_right (by decide : 1 < (11 : ℕ))).mp hJPower
    exact (show a + b + j ≤ 3912 by omega).trans (le_max_left _ _)
  · have haSmall : a ≤ 348 := hEither.resolve_right (by omega)
    let d := min b j
    obtain ⟨k, hk⟩ := hSupplier
    have hsD : s * (11 : ℕ) ^ d ≤ 2 * (c * y) :=
      correction_with_other_successor hc hRaw hk hsy hbLe hb hj
    have hzB : (11 : ℕ) ^ b ≤ 2 * z :=
      (Nat.le_of_dvd (Nat.succ_pos z) hb).trans (by omega)
    have hLower : (s + 1) * (11 : ℕ) ^ (d + b) ≤ 16 * 11 ^ e :=
      combined_successor_powers_bound hsPos hRaw.symm hsD hzB
    have hdBound : d ≤ a + 840 := by
      have hExp := scaled_eleven_exponent_le (Nat.succ_pos s) hLower hMagnitude hK
      omega
    have hjSmall : j ≤ 1188 := by
      by_contra! hjLarge
      have hLarge : 1189 ≤ d := le_min (by omega) hjLarge
      omega
    have hBOther : (11 : ℕ) ^ b ∣ c * y + 1 :=
      eleven_power_dvd_other_factor_succ (hRaw.trans (by ac_rfl)) hbLe hb
    have hbOther : (11 : ℕ) ^ b ≤ 2 * (c * y) :=
      (Nat.le_of_dvd (Nat.succ_pos _) hBOther).trans
        (by have := Nat.mul_pos (by omega : 0 < c) hyPos; omega)
    have hBSquare : (11 : ℕ) ^ (b + b) ≤ 8 * 11 ^ e := calc
      _ = (11 : ℕ) ^ b * 11 ^ b := pow_add _ _ _
      _ ≤ (2 * (c * y)) * (2 * z) := Nat.mul_le_mul hbOther hzB
      _ = 4 * (c * y * z) := by ring
      _ = 4 * (1 + 11 ^ e) := by rw [← hRaw]
      _ ≤ _ := by omega
    have hbHalf : 2 * b ≤ e := by
      by_contra! hbLarge
      have hPow : (11 : ℕ) ^ (e + 1) ≤ 11 ^ (b + b) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hSmaller : 8 * (11 : ℕ) ^ e < 11 ^ (e + 1) := by rw [pow_succ]; omega
      exact hSmaller.not_ge (hPow.trans hBSquare)
    exact (show a + b + j ≤ 1536 + e / 2 by omega).trans (le_max_right _ _)

#print axioms eleven_two_factor_terminal_weight_sum_le

end OMA.Erdos1052Z11TwoElevenTerminalWeightBound
