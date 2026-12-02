import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11NineTwoNonseedElevenPowerBound

set_option Elab.async false

private theorem eleven_power_dvd_successor {r a j D : ℕ} (hR : r + 1 = 2 ^ a * 11 ^ j * D) :
    (11 : ℕ) ^ j ∣ r + 1 := by
  rw [hR]
  exact ((dvd_refl ((11 : ℕ) ^ j)).mul_left ((2 : ℕ) ^ a)).mul_right D

private theorem eleven_power_dvd_other_correction {e r s a j A D : ℕ}
    (hs : 0 < s) (hA : 0 < A) (he : 1 ≤ e)
    (hRaw : 244 * A * r * s = 11 ^ e + 123) (hR : r + 1 = 2 ^ a * 11 ^ j * D) :
    (11 : ℕ) ^ j ∣ 123 + 244 * A * s := by
  have hRLe : r ≤ A * r * s := by
    have hAR : r ≤ A * r := by
      simpa only [Nat.mul_comm r A] using Nat.le_mul_of_pos_right r hA
    exact hAR.trans (Nat.le_mul_of_pos_right _ hs)
  have hScaled : 244 * r ≤ 11 ^ e + 123 := by
    rw [← hRaw]
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 244 hRLe
  have hPower : 11 ≤ (11 : ℕ) ^ e := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) he
  have hBound : r + 1 ≤ (11 : ℕ) ^ e := by omega
  have hDvd := eleven_power_dvd_successor hR
  have hj : j ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
    ((Nat.le_of_dvd (Nat.zero_lt_succ _) hDvd).trans hBound)
  have hShift : 244 * A * (r + 1) * s = 11 ^ e + (123 + 244 * A * s) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, hRaw, Nat.add_assoc]
  have hDvdShift := (hDvd.mul_left (244 * A)).mul_right s
  rw [hShift] at hDvdShift
  exact (Nat.dvd_add_iff_right (pow_dvd_pow 11 hj)).mpr hDvdShift

private theorem correction_lt_full_successor {A s : ℕ} (hA : 0 < A) :
    123 + 244 * A * s < 244 * A * (s + 1) := by
  have hScale : 123 < 244 * A :=
    (by decide : 123 < 244 * (1 : ℕ)).trans_le
      (Nat.mul_le_mul_left 244 (Nat.succ_le_of_lt hA))
  rw [Nat.mul_add, Nat.mul_one, Nat.add_comm 123 (244 * A * s)]
  exact Nat.add_lt_add_left hScale _

private theorem power_lt_of_second_bound {e r s a b j k A D F C L q : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hCap : A * D * F ≤ C) (hw : a + b ≤ q) (hk : k ≤ L)
    (hRaw : 244 * A * r * s = 11 ^ e + 123)
    (hR : r + 1 = 2 ^ a * 11 ^ j * D) (hS : s + 1 = 2 ^ b * 11 ^ k * F)
    (hJDvd : (11 : ℕ) ^ j ∣ 123 + 244 * A * s) :
    (11 : ℕ) ^ e < (244 * C) ^ 2 * 2 ^ (2 * q) * 11 ^ (2 * L) := by
  have hAF : A * F ≤ C := calc
    _ ≤ A * F * D := Nat.le_mul_of_pos_right _ hD
    _ = A * D * F := Nat.mul_right_comm _ _ _
    _ ≤ C := hCap
  have hj : (11 : ℕ) ^ j ≤ (244 * C) * 2 ^ b * 11 ^ k := calc
    _ ≤ 123 + 244 * A * s := Nat.le_of_dvd (Nat.add_pos_left (by decide : 0 < 123) _) hJDvd
    _ ≤ 244 * A * (s + 1) := (correction_lt_full_successor hA).le
    _ = 244 * (A * F) * 2 ^ b * 11 ^ k := by rw [hS]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 244 hAF))
  have hEleven : (11 : ℕ) ^ j * 11 ^ k ≤ (244 * C) * 2 ^ b * 11 ^ (2 * k) := calc
    _ ≤ (244 * C) * 2 ^ b * 11 ^ k * 11 ^ k := Nat.mul_le_mul_right _ hj
    _ = _ := by rw [two_mul k, pow_add (11 : ℕ) k k, Nat.mul_assoc]
  have hWeight : a + b + b ≤ 2 * q := by
    rw [two_mul q]
    exact Nat.add_le_add hw ((Nat.le_add_left b a).trans hw)
  calc
    (11 : ℕ) ^ e < 244 * A * r * s := by
      rw [hRaw]
      exact Nat.lt_add_of_pos_right (by decide)
    _ ≤ 244 * A * (r + 1) * (s + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ r)) (Nat.le_succ s)
    _ = 244 * (A * D * F) * 2 ^ (a + b) * (11 ^ j * 11 ^ k) := by
      rw [hR, hS, pow_add (2 : ℕ) a b]
      ac_rfl
    _ ≤ (244 * C) * 2 ^ (a + b) * ((244 * C) * 2 ^ b * 11 ^ (2 * k)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 244 hCap)) hEleven
    _ = (244 * C) ^ 2 * 2 ^ (a + b + b) * 11 ^ (2 * k) := by
      rw [pow_two (244 * C), pow_add (2 : ℕ) (a + b) b]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hWeight))
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 hk))

/-- Two direct successor factors with bounded binary weight give an upper bound
on the unnormalized eleven power. -/
theorem two_direct_nonseeds_eleven_power_lt {e r s a b j k A D F C L q : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * F ≤ C) (hCut : 244 * C < 11 ^ (L + 1)) (he : L + 1 ≤ e) (hw : a + b ≤ q)
    (hRaw : 244 * A * r * s = 11 ^ e + 123)
    (hR : r + 1 = 2 ^ a * 11 ^ j * D) (hS : s + 1 = 2 ^ b * 11 ^ k * F) :
    (11 : ℕ) ^ e < (244 * C) ^ 2 * 2 ^ (2 * q) * 11 ^ (2 * L) := by
  have heOne : 1 ≤ e := (Nat.succ_le_succ (Nat.zero_le L)).trans he
  have hJDvd := eleven_power_dvd_other_correction hs hA heOne hRaw hR
  by_cases hk : k ≤ L
  · exact power_lt_of_second_bound hA hD hCap hw hk hRaw hR hS hJDvd
  by_cases hj : j ≤ L
  · have hRawSwap : 244 * A * s * r = 11 ^ e + 123 := by
      rwa [Nat.mul_right_comm (244 * A) s r]
    have hCapSwap : A * F * D ≤ C := by rwa [Nat.mul_right_comm A F D]
    have hwSwap : b + a ≤ q := by rwa [Nat.add_comm b a]
    have hKDvd := eleven_power_dvd_other_correction hr hA heOne hRawSwap hS
    exact power_lt_of_second_bound hA hF hCapSwap hwSwap hj hRawSwap hS hR hKDvd
  have hDvdCorrection : (11 : ℕ) ^ (L + 1) ∣ 123 + 244 * A * s :=
    (pow_dvd_pow 11 (lt_of_not_ge hj)).trans hJDvd
  have hDvdSuccessor : (11 : ℕ) ^ (L + 1) ∣ 244 * A * (s + 1) :=
    ((pow_dvd_pow 11 (lt_of_not_ge hk)).trans (eleven_power_dvd_successor hS)).mul_left (244 * A)
  have hSubtract : 244 * A * (s + 1) - (123 + 244 * A * s) = 244 * A - 123 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm 123 (244 * A * s), Nat.add_sub_add_left]
  have hDiv := Nat.dvd_sub hDvdSuccessor hDvdCorrection
  rw [hSubtract] at hDiv
  have hPos : 0 < 244 * A - 123 := Nat.sub_pos_of_lt
    ((by decide : 123 < 244 * (1 : ℕ)).trans_le (Nat.mul_le_mul_left 244 (Nat.succ_le_of_lt hA)))
  have hACap := (Nat.le_mul_of_pos_right A hD).trans ((Nat.le_mul_of_pos_right (A * D) hF).trans hCap)
  have hLower := Nat.le_of_dvd hPos hDiv
  exact False.elim ((hLower.trans ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left 244 hACap))).not_gt hCut)

#print axioms two_direct_nonseeds_eleven_power_lt

end OMA.Erdos1052Z11NineTwoNonseedElevenPowerBound
