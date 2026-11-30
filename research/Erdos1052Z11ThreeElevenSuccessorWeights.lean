import Mathlib

namespace OMA.Erdos1052Z11ThreeElevenSuccessorWeights

set_option exponentiation.threshold 512

private theorem eleven_successor_power_le_cofactor {u d : ℕ}
    (hdPos : 0 < d) (hCofactorSmall : 244 * d < (11 : ℕ) ^ 382)
    (hCongruence : ∃ a b : ℕ, 1 ≤ a ∧ a ≤ 122 ∧ 1 ≤ b ∧ b ≤ 122 ∧
      Nat.ModEq (11 ^ 382) (a * (u * d)) b) :
    11 ^ padicValNat 11 (u + 1) ≤ 244 * d := by
  obtain ⟨a, b, _, haCap, hbPos, hbCap, hMod⟩ := hCongruence
  let g := padicValNat 11 (u + 1)
  have hResidue (k : ℕ) (hg : k ≤ g) (hCap : k ≤ 382) : (11 : ℕ) ^ k ∣ a * d + b := by
    have hReduced := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 11 hCap) hMod
    have hSuccessor : (11 : ℕ) ^ k ∣ u + 1 :=
      (Nat.pow_dvd_pow 11 hg).trans pow_padicValNat_dvd
    have hProduct : (11 : ℕ) ^ k ∣ (a * d) * (u + 1) :=
      dvd_mul_of_dvd_right hSuccessor _
    have hExpand : (a * d) * (u + 1) = a * d + a * (u * d) := by ring
    have hSum : Nat.ModEq (11 ^ k) ((a * d) * (u + 1)) (a * d + b) := by
      rw [hExpand]
      exact Nat.ModEq.add_left _ hReduced
    exact Nat.modEq_zero_iff_dvd.mp (hSum.symm.trans hProduct.modEq_zero_nat)
  have hPos : 0 < a * d + b := Nat.add_pos_right _ hbPos
  have hUpper : a * d + b ≤ 244 * d := calc
    _ ≤ 122 * d + 122 * d :=
      Nat.add_le_add (Nat.mul_le_mul_right d haCap)
        (hbCap.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 122 hdPos))
    _ = _ := by rw [← Nat.add_mul]
  have hG : g < 382 := by
    by_contra! hLate
    have hLower := Nat.le_of_dvd hPos (hResidue 382 hLate le_rfl)
    exact (hUpper.trans_lt hCofactorSmall).not_ge hLower
  exact (Nat.le_of_dvd hPos (hResidue g le_rfl hG.le)).trans hUpper

/-- The product bound on the three cofactors caps the total successor valuation. -/
theorem three_eleven_successor_weights {u v w du dv dw : ℕ}
    (hdu : 0 < du) (hdv : 0 < dv) (hdw : 0 < dw) (hCap : du * dv * dw ≤ 10 ^ 266)
    (hu : ∃ a b : ℕ, 1 ≤ a ∧ a ≤ 122 ∧ 1 ≤ b ∧ b ≤ 122 ∧
      Nat.ModEq (11 ^ 382) (a * (u * du)) b)
    (hv : ∃ a b : ℕ, 1 ≤ a ∧ a ≤ 122 ∧ 1 ≤ b ∧ b ≤ 122 ∧
      Nat.ModEq (11 ^ 382) (a * (v * dv)) b)
    (hw : ∃ a b : ℕ, 1 ≤ a ∧ a ≤ 122 ∧ 1 ≤ b ∧ b ≤ 122 ∧
      Nat.ModEq (11 ^ 382) (a * (w * dw)) b) :
    padicValNat 11 (u + 1) + padicValNat 11 (v + 1) + padicValNat 11 (w + 1) ≤ 262 := by
  have hPairCap := (Nat.le_mul_of_pos_right (du * dv) hdw).trans hCap
  have hduCap := (Nat.le_mul_of_pos_right du hdv).trans hPairCap
  have hdvCap := (Nat.le_mul_of_pos_left dv hdu).trans hPairCap
  have hdwCap := (Nat.le_mul_of_pos_left dw (Nat.mul_pos hdu hdv)).trans hCap
  have hSmall : 244 * 10 ^ 266 < (11 : ℕ) ^ 382 := by decide +kernel
  have hU := eleven_successor_power_le_cofactor hdu
    ((Nat.mul_le_mul_left 244 hduCap).trans_lt hSmall) hu
  have hV := eleven_successor_power_le_cofactor hdv
    ((Nat.mul_le_mul_left 244 hdvCap).trans_lt hSmall) hv
  have hW := eleven_successor_power_le_cofactor hdw
    ((Nat.mul_le_mul_left 244 hdwCap).trans_lt hSmall) hw
  let gu := padicValNat 11 (u + 1)
  let gv := padicValNat 11 (v + 1)
  let gw := padicValNat 11 (w + 1)
  have hPower : (11 : ℕ) ^ (gu + gv + gw) < 11 ^ 263 := calc
    _ = 11 ^ gu * 11 ^ gv * 11 ^ gw := by rw [pow_add (11 : ℕ) (gu + gv) gw, pow_add (11 : ℕ) gu gv]
    _ ≤ (244 * du) * (244 * dv) * (244 * dw) := Nat.mul_le_mul (Nat.mul_le_mul hU hV) hW
    _ = 244 ^ 3 * (du * dv * dw) := by ring
    _ ≤ 244 ^ 3 * 10 ^ 266 := Nat.mul_le_mul_left _ hCap
    _ < _ := by decide +kernel
  by_contra! hLarge
  have hLower : (11 : ℕ) ^ 263 ≤ 11 ^ (gu + gv + gw) :=
    Nat.pow_le_pow_right (by decide) (show 263 ≤ gu + gv + gw from hLarge)
  exact hPower.not_ge hLower

/-- The product bound on the two cofactors caps the total successor valuation. -/
theorem two_eleven_successor_weights {u v du dv : ℕ}
    (hdu : 0 < du) (hdv : 0 < dv) (hCap : du * dv ≤ 10 ^ 337)
    (hu : ∃ a b : ℕ, 1 ≤ a ∧ a ≤ 122 ∧ 1 ≤ b ∧ b ≤ 122 ∧
      Nat.ModEq (11 ^ 382) (a * (u * du)) b)
    (hv : ∃ a b : ℕ, 1 ≤ a ∧ a ≤ 122 ∧ 1 ≤ b ∧ b ≤ 122 ∧
      Nat.ModEq (11 ^ 382) (a * (v * dv)) b) :
    padicValNat 11 (u + 1) + padicValNat 11 (v + 1) ≤ 328 := by
  have hduCap := (Nat.le_mul_of_pos_right du hdv).trans hCap
  have hdvCap := (Nat.le_mul_of_pos_left dv hdu).trans hCap
  have hSmall : 244 * 10 ^ 337 < (11 : ℕ) ^ 382 := by decide +kernel
  have hU := eleven_successor_power_le_cofactor hdu
    ((Nat.mul_le_mul_left 244 hduCap).trans_lt hSmall) hu
  have hV := eleven_successor_power_le_cofactor hdv
    ((Nat.mul_le_mul_left 244 hdvCap).trans_lt hSmall) hv
  let gu := padicValNat 11 (u + 1)
  let gv := padicValNat 11 (v + 1)
  have hPower : (11 : ℕ) ^ (gu + gv) < 11 ^ 329 := calc
    _ = 11 ^ gu * 11 ^ gv := pow_add _ _ _
    _ ≤ (244 * du) * (244 * dv) := Nat.mul_le_mul hU hV
    _ = 244 ^ 2 * (du * dv) := by ring
    _ ≤ 244 ^ 2 * 10 ^ 337 := Nat.mul_le_mul_left _ hCap
    _ < _ := by decide +kernel
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide)).mp hPower)

end OMA.Erdos1052Z11ThreeElevenSuccessorWeights
