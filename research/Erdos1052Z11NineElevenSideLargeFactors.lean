import Init.Data.Nat.Bitwise.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NineElevenSideLargeFactors

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 6500

private def onesPower (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 =>
    let a := onesPower n k
    a &&& (a >>> 2 ^ k)

private theorem onesPower_testBit {n : ℕ} (k i : ℕ)
    (h : ∀ j < (2 : ℕ) ^ k, n.testBit (i + j) = true) :
    (onesPower n k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    simpa only [onesPower, Nat.add_zero] using h 0 (by decide)
  | succ k ih =>
    simp only [onesPower, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true_iff]
    have hPow : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    refine ⟨ih i ?_, ih (2 ^ k + i) ?_⟩
    · intro j hj
      exact h j (by omega)
    · intro j hj
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        h (2 ^ k + j) (by omega)

private def ones45 (n : ℕ) : ℕ :=
  onesPower n 5 &&& (onesPower n 3 >>> 32) &&& (onesPower n 2 >>> 40) &&& (n >>> 44)

private theorem ones45_testBit {n i : ℕ} (h : ∀ j < 45, n.testBit (i + j) = true) :
    (ones45 n).testBit i = true := by
  simp only [ones45, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true_iff, and_assoc]
  refine ⟨onesPower_testBit 5 i ?_, onesPower_testBit 3 (32 + i) ?_,
    onesPower_testBit 2 (40 + i) ?_, ?_⟩
  · intro j hj
    exact h j (by omega)
  · intro j hj
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h (32 + j) (by omega)
  · intro j hj
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h (40 + j) (by omega)
  · simpa only [Nat.add_comm] using h 44 (by decide)

private def scanPage (page : ℕ) : Bool :=
  (List.range 100).all fun i => decide (ones45 ((11 : ℕ) ^ (100 * page + i)) = 0)

private theorem scan_pages : (List.range 16).all scanPage = true := by
  decide +kernel

private theorem pow_eleven_ones45_eq_zero {d : ℕ} (hd : d ≤ 1500) :
    ones45 ((11 : ℕ) ^ d) = 0 := by
  have hPage := List.all_eq_true.mp scan_pages (d / 100) (List.mem_range.mpr (by omega))
  have hIndex := List.all_eq_true.mp hPage (d % 100)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change decide (ones45 ((11 : ℕ) ^ (100 * (d / 100) + d % 100)) = 0) = true at hIndex
  rw [Nat.div_add_mod] at hIndex
  exact of_decide_eq_true hIndex

private theorem upper_gap_of_ones45_eq_zero {n W : ℕ} (hZero : ones45 n = 0) (hW : 45 ≤ W) :
    n % 2 ^ W + 2 ^ (W - 45) < 2 ^ W := by
  by_contra! hNear
  let S := (2 : ℕ) ^ (W - 45)
  let R := n % (2 : ℕ) ^ W
  have hScale : (2 : ℕ) ^ W = 2 ^ 45 * S := by
    change _ = 2 ^ 45 * 2 ^ (W - 45)
    rw [← pow_add, Nat.add_sub_of_le hW]
  have hAdd : (2 : ℕ) ^ 45 - 1 + 1 = 2 ^ 45 := by decide
  have hHi : R < ((2 : ℕ) ^ 45 - 1 + 1) * S := by
    rw [hAdd, ← hScale]
    exact Nat.mod_lt _ (Nat.pow_pos Nat.zero_lt_two)
  have hLo : ((2 : ℕ) ^ 45 - 1) * S ≤ R := by
    apply Nat.le_of_add_le_add_right (b := S)
    calc
      _ = ((2 : ℕ) ^ 45 - 1 + 1) * S := by ring
      _ = (2 : ℕ) ^ W := by rw [hAdd, hScale]
      _ ≤ _ := hNear
  have hDiv : R / S = (2 : ℕ) ^ 45 - 1 := Nat.div_eq_of_lt_le hLo hHi
  have hBit (j : ℕ) (hj : j < 45) : n.testBit (W - 45 + j) = true := by
    have hWindow : (R >>> (W - 45)).testBit j = true := by
      rw [Nat.shiftRight_eq_div_pow, show R / 2 ^ (W - 45) = 2 ^ 45 - 1 from hDiv,
        Nat.testBit_two_pow_sub_one, decide_eq_true hj]
    rw [Nat.testBit_shiftRight, show R = n % 2 ^ W by rfl, Nat.testBit_mod_two_pow,
      decide_eq_true (show W - 45 + j < W by omega), Bool.true_and] at hWindow
    exact hWindow
  have hRun := ones45_testBit hBit
  rw [hZero] at hRun
  simp at hRun

private theorem four_factor_telescoping {y z r t L : ℕ}
    (hy : L ≤ y + 1) (hz : L ≤ z + 1) (hr : L ≤ r + 1) (ht : L ≤ t + 1) :
    ∃ Δ : ℕ, (y + 1) * (z + 1) * (r + 1) * (t + 1) = y * z * r * t + Δ ∧
      L * Δ ≤ 4 * ((y + 1) * (z + 1) * (r + 1) * (t + 1)) := by
  let S := (y + 1) * (z + 1) * (r + 1) * (t + 1)
  let Δ := (z + 1) * (r + 1) * (t + 1) + y * (r + 1) * (t + 1) + y * z * (t + 1) + y * z * r
  refine ⟨Δ, by dsimp only [Δ]; ring, ?_⟩
  change L * Δ ≤ 4 * S
  have h₁ : L * ((z + 1) * (r + 1) * (t + 1)) ≤ S := calc
    _ = L * (z + 1) * (r + 1) * (t + 1) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hy))
  have h₂ : L * (y * (r + 1) * (t + 1)) ≤ S := calc
    _ = y * L * (r + 1) * (t + 1) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) hz))
  have h₃ : L * (y * z * (t + 1)) ≤ S := calc
    _ = y * z * L * (t + 1) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) hr)
  have h₄ : L * (y * z * r) ≤ S := calc
    _ = y * z * r * L := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
      (Nat.le_succ _)) ht
  calc
    _ = L * ((z + 1) * (r + 1) * (t + 1)) + L * (y * (r + 1) * (t + 1)) +
        L * (y * z * (t + 1)) + L * (y * z * r) := by dsimp only [Δ]; ring
    _ ≤ S + S + S + S := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) h₄
    _ = _ := by ring

/-- Four large successors on the eleven side would require a forty-five-bit
run of ones in the binary expansion of a bounded power of eleven. -/
theorem nine_eleven_side_large_factors_impossible {y z r t e W J P : ℕ}
    (hy : (2 : ℕ) ^ 260 ≤ y + 1) (hz : (2 : ℕ) ^ 260 ≤ z + 1)
    (hr : (2 : ℕ) ^ 260 ≤ r + 1) (ht : (2 : ℕ) ^ 260 ≤ t + 1)
    (hSuccProd : (y + 1) * (z + 1) * (r + 1) * (t + 1) = r * t * (4 * 2 ^ W * 11 ^ J * P))
    (hwLo : 2743 ≤ W) (hwHi : W ≤ 4933) (hjle : J ≤ e) (hCap : P ≤ 2 ^ 203)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e) : False := by
  let N := (11 : ℕ) ^ J
  let T := (2 : ℕ) ^ W
  let Q := 488 * T * N * P
  have hNPos : 0 < N := Nat.pow_pos (by decide)
  have hTPos : 0 < T := Nat.pow_pos Nat.zero_lt_two
  have hTwo : 2 ≤ (2 : ℕ) ^ 260 := by decide
  have hrt : 0 < r * t := Nat.mul_pos (by omega) (by omega)
  obtain ⟨Δ, hTel, hDiff⟩ := four_factor_telescoping hy hz hr ht
  have hRawProd : r * t * Q = r * t * (1 + 11 ^ e) + 122 * Δ := calc
    _ = 122 * ((y + 1) * (z + 1) * (r + 1) * (t + 1)) := by
      rw [hSuccProd]
      dsimp only [Q, T, N]
      ring
    _ = r * t * (122 * (y * z)) + 122 * Δ := by rw [hTel]; ring
    _ = _ := by rw [hRaw]
  have hQLo : 1 + 11 ^ e ≤ Q := by
    apply Nat.le_of_mul_le_mul_left (c := r * t) _ hrt
    rw [hRawProd]
    exact Nat.le_add_right _ _
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le (show 11 ^ e ≤ Q by omega)
  have hDPos : 0 < D := by omega
  have hDvdQ : N ∣ Q := ⟨488 * T * P, by dsimp only [Q]; ac_rfl⟩
  have hDvdE : N ∣ 11 ^ e := pow_dvd_pow 11 hjle
  have hDvdD : N ∣ D := (Nat.dvd_add_iff_right hDvdE).mpr (hD ▸ hDvdQ)
  obtain ⟨d, hd⟩ := hDvdD
  have hdPos : 0 < d := by
    by_contra! hZero
    have hdZero : d = 0 := by omega
    rw [hdZero, mul_zero] at hd
    omega
  let δ := e - J
  have hE : (11 : ℕ) ^ e = N * 11 ^ δ := by
    dsimp only [N, δ]
    rw [← pow_add, Nat.add_sub_of_le hjle]
  have hFinal : 488 * T * P = 11 ^ δ + d := by
    apply Nat.eq_of_mul_eq_mul_left hNPos
    calc
      _ = Q := by dsimp only [Q]; ac_rfl
      _ = 11 ^ e + D := hD
      _ = _ := by rw [hE, hd, Nat.mul_add]
  have hDeltaEq : r * t * D = r * t + 122 * Δ := by
    rw [hD] at hRawProd
    simp only [Nat.mul_add, Nat.mul_one] at hRawProd
    omega
  have hDLe : (2 : ℕ) ^ 260 * D ≤ 2 ^ 260 + 1952 * T * N * P := by
    apply Nat.le_of_mul_le_mul_left (c := r * t) _ hrt
    calc
      _ = 2 ^ 260 * (r * t * D) := by ac_rfl
      _ = 2 ^ 260 * (r * t) + 122 * (2 ^ 260 * Δ) := by rw [hDeltaEq]; ring
      _ ≤ 2 ^ 260 * (r * t) + 122 * (4 * ((y + 1) * (z + 1) * (r + 1) * (t + 1))) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hDiff) _
      _ = _ := by rw [hSuccProd]; dsimp only [T, N]; ring
  have hTNLarge : (2 : ℕ) ^ 46 < T * N :=
    (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (show 46 < W by omega)).trans_le
      (Nat.le_mul_of_pos_right T hNPos)
  have hConstant : (2 : ℕ) ^ 305 < 2 ^ 259 * (T * N) := calc
    _ = 2 ^ 259 * 2 ^ 46 := by rw [← pow_add]
    _ < _ := Nat.mul_lt_mul_of_pos_left hTNLarge (Nat.pow_pos Nat.zero_lt_two)
  have hCoefficient : 1952 * (2 : ℕ) ^ 45 * P < 2 ^ 259 :=
    (Nat.mul_le_mul_left _ hCap).trans_lt (by decide +kernel)
  have hdScaled : (2 : ℕ) ^ 260 * (N * (2 ^ 45 * d)) < 2 ^ 260 * (N * T) := calc
    _ = 2 ^ 45 * (2 ^ 260 * D) := by rw [hd]; ac_rfl
    _ ≤ 2 ^ 45 * (2 ^ 260 + 1952 * T * N * P) := Nat.mul_le_mul_left _ hDLe
    _ = 2 ^ 305 + (1952 * 2 ^ 45 * P) * (T * N) := by
      rw [show (2 : ℕ) ^ 305 = 2 ^ 45 * 2 ^ 260 by rw [← pow_add]]
      ring
    _ < 2 ^ 259 * (T * N) + 2 ^ 259 * (T * N) :=
      Nat.add_lt_add hConstant (Nat.mul_lt_mul_of_pos_right hCoefficient (Nat.mul_pos hTPos hNPos))
    _ = _ := by rw [show (2 : ℕ) ^ 260 = 2 ^ 259 + 2 ^ 259 by decide +kernel]; ring
  have hdTight : (2 : ℕ) ^ 45 * d < T :=
    Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left hdScaled)
  have hδPower : (11 : ℕ) ^ δ < 2 ^ 5145 := calc
    _ < 488 * T * P := hFinal ▸ Nat.lt_add_of_pos_right hdPos
    _ ≤ 488 * T * 2 ^ 203 := Nat.mul_le_mul_left _ hCap
    _ = (488 * 2 ^ 203) * T := by ac_rfl
    _ < 2 ^ 212 * T := Nat.mul_lt_mul_of_pos_right (by decide +kernel) hTPos
    _ = 2 ^ (212 + W) := by dsimp only [T]; rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hδ : δ ≤ 1500 := by
    by_contra! hAbove
    exact (hδPower.trans (by decide +kernel : (2 : ℕ) ^ 5145 < 11 ^ 1501)).not_ge
      (Nat.pow_le_pow_right (by decide) (show 1501 ≤ δ by omega))
  have hGap := upper_gap_of_ones45_eq_zero (pow_eleven_ones45_eq_zero hδ) (show 45 ≤ W by omega)
  have hdWindow : d < (2 : ℕ) ^ (W - 45) := by
    apply Nat.lt_of_mul_lt_mul_left (a := (2 : ℕ) ^ 45)
    rw [← pow_add, Nat.add_sub_of_le (show 45 ≤ W by omega)]
    exact hdTight
  have hResidueLt : (11 : ℕ) ^ δ % 2 ^ W + d < 2 ^ W :=
    (Nat.add_le_add_left hdWindow.le _).trans_lt hGap
  have hdLt : d < (2 : ℕ) ^ W := (Nat.le_add_left _ _).trans_lt hResidueLt
  have hDiv : T ∣ (11 : ℕ) ^ δ + d := hFinal ▸
    ((dvd_refl T).mul_left 488).mul_right P
  have hRem := Nat.mod_eq_zero_of_dvd hDiv
  change ((11 : ℕ) ^ δ + d) % 2 ^ W = 0 at hRem
  rw [Nat.add_mod, Nat.mod_eq_of_lt hdLt, Nat.mod_eq_of_lt hResidueLt] at hRem
  omega

#print axioms nine_eleven_side_large_factors_impossible

end OMA.Erdos1052Z11NineElevenSideLargeFactors
