import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NineEarlyIdleElevenBounds

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 3000

private theorem power_le_of_successor_and_dvd {b C z e k : ℕ}
    (hb : 1 < b) (hC : 2 ≤ C) (hk : 0 < k) (hke : k ≤ e)
    (hzForm : C * b ^ k = z + 1) (hzDvd : z ∣ 1 + b ^ e) :
    b ^ k ≤ 2 * C ^ (e / k - 1) := by
  let q := e / k
  let f := e % k
  have hqPos : 0 < q := Nat.div_pos hke hk
  have hf : f < k := Nat.mod_lt _ hk
  have hSplit : k * q + f = e := Nat.div_add_mod _ _
  have hMod : C * b ^ k ≡ 1 [MOD z] := by
    rw [hzForm]
    exact Nat.add_modEq_left
  have hPower := (hMod.pow q).mul_right (b ^ f)
  rw [mul_pow, ← pow_mul, Nat.mul_assoc, ← pow_add, hSplit, one_pow, one_mul] at hPower
  have hSum : C ^ q * (1 + b ^ e) ≡ C ^ q + b ^ f [MOD z] := by
    simpa only [Nat.mul_add, Nat.mul_one] using hPower.add_left (C ^ q)
  have hDiv : z ∣ C ^ q + b ^ f := (hSum.dvd_iff (dvd_refl _)).mp (hzDvd.mul_left _)
  have hSumPos : 0 < C ^ q + b ^ f := by positivity
  have hRemainder : b ^ f + 1 ≤ b ^ k := (Nat.pow_lt_pow_iff_right hb).mpr hf
  have hProduct : C * b ^ k ≤ C ^ q + b ^ k := by
    have := Nat.le_of_dvd hSumPos hDiv
    omega
  have hReduce : (C - 1) * b ^ k ≤ C ^ q := by
    rw [Nat.mul_sub_right_distrib, one_mul]
    omega
  have hqSucc : C ^ q = C ^ (q - 1) * C := by
    rw [← pow_succ, show q - 1 + 1 = q by omega]
  refine Nat.le_of_mul_le_mul_left (c := C) ?_ (by omega)
  change C * b ^ k ≤ C * (2 * C ^ (q - 1))
  calc
    _ ≤ (2 * (C - 1)) * b ^ k := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * ((C - 1) * b ^ k) := by ring
    _ ≤ 2 * C ^ q := Nat.mul_le_mul_left _ hReduce
    _ = _ := by rw [hqSucc]; ring

/-- An idle successor at most (2^{1401}) bounds the eleven exponent
in the two-binary-parent case once the weight of the eleven-side child is at most 2783. -/
theorem nine_early_idle_eleven_bounds {e y z r A D F j k ell w : ℕ}
    (hD : 0 < D) (hCap : A * D * F ≤ 2 ^ 1344)
    (hJ : j + k + ell ≤ e) (hW : w ≤ 2783) (hEll : ell ≤ k + 391)
    (hSmallK : k ≤ 2 → j + k + ell ≤ 787) (hLargeK : 3 ≤ k → j = 2)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hY : y + 1 = 2 * 11 ^ j * A * r) (hZ : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ w * 11 ^ ell * F) (hSmallZ : z + 1 ≤ 2 ^ 1401) :
    e ≤ 2262 := by
  have hWeightCap : (2 : ℕ) ^ w ≤ 2 ^ 2783 := Nat.pow_le_pow_right (by decide) hW
  have hPowHi : (11 : ℕ) ^ e < 11 ^ (j + k + ell + 1196) := calc
    _ < 122 * (y * z) := by rw [hRaw]; omega
    _ ≤ 122 * ((y + 1) * (z + 1)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
    _ ≤ 122 * ((2 * 11 ^ j * A * (r + 1)) * (z + 1)) := by
      rw [hY]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    _ = (488 * (2 ^ w * (A * D * F))) * 11 ^ (j + k + ell) := by
      rw [hZ, hR, pow_add (11 : ℕ) (j + k), pow_add (11 : ℕ) j]
      ring
    _ ≤ (488 * (2 ^ 2783 * 2 ^ 1344)) * 11 ^ (j + k + ell) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hWeightCap hCap))
    _ < 11 ^ 1196 * 11 ^ (j + k + ell) :=
      Nat.mul_lt_mul_of_pos_right (by decide +kernel) (Nat.pow_pos (by decide))
    _ = _ := by rw [← pow_add, Nat.add_comm 1196]
  have heCap : e ≤ j + k + ell + 1195 := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp hPowHi
    omega
  by_cases hkSmall : k ≤ 2
  · have := hSmallK hkSmall
    omega
  have hjTwo := hLargeK (by omega)
  have heLinear : e ≤ 1588 + 2 * k := by omega
  have hkCap : k ≤ 337 := by
    by_contra! hkLarge
    let C := 2 * D
    have hC : 2 ≤ C := by dsimp only [C]; omega
    have hzForm : C * 11 ^ k = z + 1 := by rw [hZ]; dsimp only [C]; ring
    have hCMax : C ≤ 2 ^ 232 := by
      refine Nat.le_of_mul_le_mul_right (c := (11 : ℕ) ^ 338) ?_ (Nat.pow_pos (by decide))
      calc
        _ ≤ C * 11 ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ 2 ^ 1401 := hzForm.trans_le hSmallZ
        _ ≤ _ := by decide +kernel
    have hzDvd : z ∣ 1 + 11 ^ e := by
      rw [← hRaw, ← Nat.mul_assoc]
      exact dvd_mul_left _ _
    have hq : e / k < 7 := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega)
    have hTop := power_le_of_successor_and_dvd (by decide : 1 < (11 : ℕ)) hC
      (by omega : 0 < k) (by omega : k ≤ e) hzForm hzDvd
    have hImpossible : (11 : ℕ) ^ k < 11 ^ 338 := calc
      _ ≤ 2 * C ^ (e / k - 1) := hTop
      _ ≤ 2 * (2 ^ 232) ^ 5 := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left hCMax _).trans (Nat.pow_le_pow_right (by decide +kernel) (by omega)))
      _ < _ := by decide +kernel
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega : 338 ≤ k))) hImpossible
  omega

#print axioms nine_early_idle_eleven_bounds

end OMA.Erdos1052Z11NineEarlyIdleElevenBounds
