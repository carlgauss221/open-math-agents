import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11NineThreeElevenHighCases

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 90000

private theorem eleven_weight_dvd_complement_succ {e a p u : ℕ} (ha : a ≤ e)
    (hRaw : u * p = 1 + 11 ^ e) (hSucc : (11 : ℕ) ^ a ∣ p + 1) :
    (11 : ℕ) ^ a ∣ u + 1 := by
  have hScaled := hSucc.mul_left u
  rw [Nat.mul_add, hRaw, Nat.mul_one,
    show (1 + (11 : ℕ) ^ e) + u = 11 ^ e + (u + 1) by omega] at hScaled
  exact (Nat.dvd_add_iff_right (pow_dvd_pow 11 ha)).mpr hScaled

private theorem eleven_weight_dvd_third_difference {e a u v q : ℕ}
    (ha : a ≤ e) (hu : 0 < u) (hv : 0 < v) (hq : 0 < q)
    (hRaw : 122 * (u * v * q) = 1 + 11 ^ e)
    (hV : (11 : ℕ) ^ a ∣ v + 1) (hQ : (11 : ℕ) ^ a ∣ q + 1) :
    (11 : ℕ) ^ a ∣ 122 * u - 1 := by
  have hProdDvd : (11 : ℕ) ^ a ∣ v * q - 1 := by
    have hDvd := Nat.dvd_sub (hV.mul_right (q + 1)) (Nat.dvd_add hV hQ)
    have hSub : (v + 1) * (q + 1) - ((v + 1) + (q + 1)) = v * q - 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    rwa [hSub] at hDvd
  have hvq : v * q ≡ 1 [MOD 11 ^ a] := by
    have h := (Nat.modEq_zero_iff_dvd.mpr hProdDvd).add_right 1
    rwa [Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos hv hq)), Nat.zero_add] at h
  have hRawMod : 122 * (u * v * q) ≡ 1 [MOD 11 ^ a] := by
    rw [hRaw, Nat.add_comm]
    simpa only [Nat.zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 11 ha)).add_right 1
  have huMod : 122 * u ≡ 1 [MOD 11 ^ a] := calc
    _ ≡ (122 * u) * (v * q) [MOD 11 ^ a] := by
      simpa only [mul_one] using (hvq.mul_left (122 * u)).symm
    _ ≡ _ [MOD 11 ^ a] := by
      rw [show (122 * u) * (v * q) = 122 * (u * v * q) by ring]
      exact hRawMod
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos (by decide : 0 < (122 : ℕ)) hu)), Nat.zero_add]
  exact huMod

private theorem three_eleven_weights_sum_lower {e r y z t A D H F j k h w l : ℕ}
    (hA : 0 < A) (hCap : A * D * H ≤ 10 ^ 508) (hw : 88738 ≤ w)
    (hRaw : 122 * (y * z * t) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (ht : t + 1 = 2 * 11 ^ h * H) (hR : r + 1 = 2 ^ w * 11 ^ l * F)
    (hGap : (11 : ℕ) ^ e % 2 ^ 88738 + 2 ^ 88700 < 2 ^ 88738) : 25001 ≤ j + k + h := by
  by_contra! hSmall
  let d := 1 + 122 * z * t * (2 * 11 ^ j * A + 1)
  have hdPos : 0 < d := by dsimp only [d]; omega
  have hzCap : z ≤ 2 * 11 ^ k * D := hz ▸ Nat.le_succ z
  have htCap : t ≤ 2 * 11 ^ h * H := ht ▸ Nat.le_succ t
  have hJPos : 0 < (11 : ℕ) ^ j * A := Nat.mul_pos (Nat.pow_pos (by decide)) hA
  have hCoeff : 2 * 11 ^ j * A + 1 ≤ 3 * 11 ^ j * A := by
    rw [Nat.mul_assoc 2, Nat.mul_assoc 3]
    omega
  have hdCap : d ≤ 1 + 1464 * 10 ^ 508 * 11 ^ 25000 := calc
    _ ≤ 1 + 122 * (2 * 11 ^ k * D) * (2 * 11 ^ h * H) * (3 * 11 ^ j * A) :=
      Nat.add_le_add_left (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 122 hzCap) htCap) hCoeff) 1
    _ = 1 + 1464 * (A * D * H) * 11 ^ (j + k + h) := by
      rw [pow_add (11 : ℕ) (j + k) h, pow_add (11 : ℕ) j k]
      ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 1464 hCap)
      (Nat.pow_le_pow_right (by decide) (show j + k + h ≤ 25000 by omega))) 1
  have hCorrection : 11 ^ e + d = 244 * 11 ^ j * A * z * t * (r + 1) := calc
    _ = (1 + 11 ^ e) + 122 * z * t * (2 * 11 ^ j * A + 1) := by dsimp only [d]; ring
    _ = 122 * z * t * (y + 1) + 122 * z * t * (2 * 11 ^ j * A) := by rw [← hRaw]; ring
    _ = _ := by rw [hy]; ring
  have hrDiv : (2 : ℕ) ^ 88738 ∣ r + 1 := by
    rw [hR]
    exact ((pow_dvd_pow 2 hw).mul_right _).mul_right _
  have hDvd : (2 : ℕ) ^ 88738 ∣ 11 ^ e + d := hCorrection ▸ hrDiv.mul_left _
  have hdUpper : d ≤ (2 : ℕ) ^ 88700 := hdCap.trans (by decide +kernel)
  have hLess : 11 ^ e % 2 ^ 88738 + d < 2 ^ 88738 :=
    (Nat.add_le_add_left hdUpper _).trans_lt hGap
  have hdLess : d < 2 ^ 88738 := (Nat.le_add_left d _).trans_lt hLess
  have hZero := Nat.mod_eq_zero_of_dvd hDvd
  rw [Nat.add_mod, Nat.mod_eq_of_lt hdLess, Nat.mod_eq_of_lt hLess] at hZero
  omega

/-- With a large binary weight at the supplied nonseed, either both idle
factors have large eleven weights, or the larger idle weight dominates the sum. -/
theorem three_eleven_high_cases {e r y z t A D H F j k h w l : ℕ}
    (hyPos : 0 < y) (hzPos : 0 < z) (htPos : 0 < t)
    (hA : 0 < A) (hD : 0 < D) (hH : 0 < H) (hF : 0 < F)
    (hCap : A * D * H * F ≤ 10 ^ 508) (hOrder : h ≤ k)
    (hje : j ≤ e) (hke : k ≤ e) (hhe : h ≤ e) (hw : 88738 ≤ w)
    (hRaw : 122 * (y * z * t) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (ht : t + 1 = 2 * 11 ^ h * H) (hR : r + 1 = 2 ^ w * 11 ^ l * F)
    (hGap : (11 : ℕ) ^ e % 2 ^ 88738 + 2 ^ 88700 < 2 ^ 88738) :
    (2000 ≤ h ∧ j = 0 ∧ (11 : ℕ) ^ h ∣ 122 * y - 1) ∨
      (h < 2000 ∧ j + h ≤ 1999 ∧ 23002 ≤ k ∧ (11 : ℕ) ^ k ∣ 122 * y * t + 1) := by
  have hADH : A * D * H ≤ 10 ^ 508 := (Nat.le_mul_of_pos_right _ hF).trans hCap
  have hDH : D * H ≤ 10 ^ 508 := (Nat.le_mul_of_pos_left _ hA).trans
    (by simpa only [Nat.mul_assoc] using hADH)
  have hHCap : H ≤ 10 ^ 508 := (Nat.le_mul_of_pos_left _ hD).trans hDH
  have hSum := three_eleven_weights_sum_lower hA hADH hw hRaw hy hz ht hR hGap
  have hYDiv : (11 : ℕ) ^ j ∣ y + 1 := by
    rw [hy]
    exact (((dvd_refl _).mul_left 2).mul_right A).mul_right r
  have hZDiv : (11 : ℕ) ^ k ∣ z + 1 := by
    rw [hz]
    exact ((dvd_refl _).mul_left 2).mul_right D
  have hTDiv : (11 : ℕ) ^ h ∣ t + 1 := by
    rw [ht]
    exact ((dvd_refl _).mul_left 2).mul_right H
  have hRawT : 122 * (t * y * z) = 1 + 11 ^ e := by
    rw [show 122 * (t * y * z) = 122 * (y * z * t) by ring, hRaw]
  have hZero : j = 0 ∨ k = 0 ∨ h = 0 := by
    by_contra! hAll
    have hDvdT := eleven_weight_dvd_third_difference (a := 1) (show 1 ≤ e by omega)
      htPos hyPos hzPos hRawT
      ((pow_dvd_pow 11 (show 1 ≤ j by omega)).trans hYDiv)
      ((pow_dvd_pow 11 (show 1 ≤ k by omega)).trans hZDiv)
    have hPlusT := (pow_dvd_pow 11 (show 1 ≤ h by omega)).trans hTDiv
    have hConstDvd := Nat.dvd_sub (hPlusT.mul_left 122) hDvdT
    rw [show 122 * (t + 1) - (122 * t - 1) = 123 by rw [Nat.mul_add]; omega] at hConstDvd
    exact (by decide : ¬ (11 : ℕ) ^ 1 ∣ 123) hConstDvd
  by_cases hh : 2000 ≤ h
  · exact Or.inl ⟨hh, by omega, eleven_weight_dvd_third_difference hhe hyPos hzPos htPos hRaw
      ((pow_dvd_pow 11 hOrder).trans hZDiv) hTDiv⟩
  have hSmall : j + h ≤ 1999 := by
    by_cases hj : j = 0
    · omega
    have hhZero : h = 0 := by omega
    have htTwo : t + 1 = 2 * H := by simpa only [hhZero, pow_zero, Nat.mul_one] using ht
    have hOneSmall : ¬ (500 ≤ j ∧ 500 ≤ k) := by
      rintro ⟨hj500, hk500⟩
      have hDvd := eleven_weight_dvd_third_difference (hj500.trans hje) htPos hyPos hzPos hRawT
        ((pow_dvd_pow 11 hj500).trans hYDiv) ((pow_dvd_pow 11 hk500).trans hZDiv)
      have hBound : 122 * t - 1 < 11 ^ 500 := calc
        _ < 122 * (t + 1) := by omega
        _ = 244 * H := by rw [htTwo]; ring
        _ ≤ 244 * 10 ^ 508 := Nat.mul_le_mul_left _ hHCap
        _ < _ := by decide +kernel
      exact hBound.not_ge (Nat.le_of_dvd (by omega) hDvd)
    have hk500 : 500 ≤ k := by
      by_contra! hkSmall
      have hRawY : (122 * (z * t)) * y = 1 + 11 ^ e := by
        rw [show (122 * (z * t)) * y = 122 * (y * z * t) by ring, hRaw]
      have hComplement := eleven_weight_dvd_complement_succ hje hRawY hYDiv
      have hzCap : z ≤ 2 * 11 ^ k * D := hz ▸ Nat.le_succ z
      have htCap : t ≤ 2 * H := htTwo ▸ Nat.le_succ t
      have hPad : 1 ≤ (D * H) * 11 ^ k :=
        Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos hD hH) (Nat.pow_pos (by decide)))
      have hBound : 122 * (z * t) + 1 < 11 ^ (k + 500) := calc
        _ ≤ 122 * ((2 * 11 ^ k * D) * (2 * H)) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul hzCap htCap)) 1
        _ = 488 * (D * H) * 11 ^ k + 1 := by ring
        _ ≤ 488 * (D * H) * 11 ^ k + (D * H) * 11 ^ k := Nat.add_le_add_left hPad _
        _ = 489 * (D * H) * 11 ^ k := by ring
        _ ≤ 489 * 10 ^ 508 * 11 ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hDH)
        _ < 11 ^ 500 * 11 ^ k := Nat.mul_lt_mul_of_pos_right (by decide +kernel)
          (Nat.pow_pos (by decide))
        _ = _ := by rw [← pow_add, Nat.add_comm 500 k]
      have hjSmall : j < k + 500 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
        ((Nat.le_of_dvd (Nat.succ_pos _) hComplement).trans_lt hBound)
      omega
    have hjSmall : ¬ 500 ≤ j := fun hj500 => hOneSmall ⟨hj500, hk500⟩
    omega
  have hRawZ : (122 * y * t) * z = 1 + 11 ^ e := by
    rw [show (122 * y * t) * z = 122 * (y * z * t) by ring, hRaw]
  exact Or.inr ⟨by omega, hSmall, by omega,
    eleven_weight_dvd_complement_succ hke hRawZ hZDiv⟩

#print axioms three_eleven_high_cases

end OMA.Erdos1052Z11NineThreeElevenHighCases
