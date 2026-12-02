import Erdos1052Z11NineElevenSideLargeFactors

namespace OMA.Erdos1052Z11NineSharedElevenLarge

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 6500

open private four_factor_telescoping onesPower onesPower_testBit
  from Erdos1052Z11NineElevenSideLargeFactors

private def ones15 (n : ℕ) : ℕ :=
  onesPower n 3 &&& (onesPower n 2 >>> 8) &&& (onesPower n 1 >>> 12) &&& (n >>> 14)

private theorem ones15_testBit {n i : ℕ} (h : ∀ j < 15, n.testBit (i + j) = true) :
    (ones15 n).testBit i = true := by
  simp only [ones15, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true_iff, and_assoc]
  refine ⟨onesPower_testBit 3 i ?_, onesPower_testBit 2 (8 + i) ?_,
    onesPower_testBit 1 (12 + i) ?_, ?_⟩
  · intro j hj
    exact h j (by omega)
  · intro j hj
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h (8 + j) (by omega)
  · intro j hj
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h (12 + j) (by omega)
  · simpa only [Nat.add_comm] using h 14 (by decide)

private def firstWeight (f : ℕ) : ℕ := max 2743 (f - 211)

private def lastWeight (f : ℕ) : ℕ := min 4933 (f - 4)

private def windowMask (n f : ℕ) : ℕ :=
  ones15 (n >>> (firstWeight f - 12)) % 2 ^ (lastWeight f + 1 - firstWeight f)

-- The rational approximation supplies a candidate floor. The kernel checks
-- it against two adjacent powers of two for each exponent.
private def checkMask (δ : ℕ) : Bool :=
  let n := (11 : ℕ) ^ δ
  let f := 3283 * δ / 949
  decide (2 ^ f ≤ n ∧ n < 2 ^ (f + 1) ∧ windowMask n f = 0)

private theorem checked_masks :
    (List.range 693).all (fun i => checkMask (795 + i)) = true := by
  decide +kernel

private theorem windowMask_eq_zero {δ : ℕ} (hLo : 795 ≤ δ) (hHi : δ ≤ 1487) :
    windowMask ((11 : ℕ) ^ δ) ((11 : ℕ) ^ δ).log2 = 0 := by
  have hResult := List.all_eq_true.mp checked_masks (δ - 795)
    (List.mem_range.mpr (by omega))
  change checkMask (795 + (δ - 795)) = true at hResult
  rw [Nat.add_sub_of_le hLo] at hResult
  unfold checkMask at hResult
  obtain ⟨hFloor, hCeil, hMask⟩ := of_decide_eq_true hResult
  have hn : (11 : ℕ) ^ δ ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  rw [(Nat.log2_eq_iff hn).mpr ⟨hFloor, hCeil⟩]
  exact hMask

private theorem residue_gap_of_zero_mask {n W f : ℕ} (hZero : windowMask n f = 0)
    (hFirst : firstWeight f ≤ W) (hLast : W ≤ lastWeight f) :
    n % 2 ^ (W + 3) + 2 ^ (W - 12) < 2 ^ (W + 3) := by
  by_contra! hNear
  let S := (2 : ℕ) ^ (W - 12)
  let R := n % (2 : ℕ) ^ (W + 3)
  have hFirstLarge : 12 ≤ firstWeight f := (by decide : 12 ≤ 2743).trans (le_max_left _ _)
  have hScale : (2 : ℕ) ^ (W + 3) = 2 ^ 15 * S := by
    change _ = 2 ^ 15 * 2 ^ (W - 12)
    rw [← pow_add, show 15 + (W - 12) = W + 3 by omega]
  have hAdd : (2 : ℕ) ^ 15 - 1 + 1 = 2 ^ 15 := by decide
  have hHi : R < ((2 : ℕ) ^ 15 - 1 + 1) * S := by
    rw [hAdd, ← hScale]
    exact Nat.mod_lt _ (Nat.pow_pos Nat.zero_lt_two)
  have hLo : ((2 : ℕ) ^ 15 - 1) * S ≤ R := by
    apply Nat.le_of_add_le_add_right (b := S)
    calc
      _ = ((2 : ℕ) ^ 15 - 1 + 1) * S := by ring
      _ = (2 : ℕ) ^ (W + 3) := by rw [hAdd, hScale]
      _ ≤ _ := hNear
  have hDiv : R / S = (2 : ℕ) ^ 15 - 1 := Nat.div_eq_of_lt_le hLo hHi
  have hBit (j : ℕ) (hj : j < 15) :
      (n >>> (firstWeight f - 12)).testBit (W - firstWeight f + j) = true := by
    have hWindow : (R >>> (W - 12)).testBit j = true := by
      rw [Nat.shiftRight_eq_div_pow, show R / 2 ^ (W - 12) = 2 ^ 15 - 1 from hDiv,
        Nat.testBit_two_pow_sub_one, decide_eq_true hj]
    rw [Nat.testBit_shiftRight, show R = n % 2 ^ (W + 3) by rfl, Nat.testBit_mod_two_pow,
      decide_eq_true (show W - 12 + j < W + 3 by omega), Bool.true_and] at hWindow
    rw [Nat.testBit_shiftRight, show firstWeight f - 12 + (W - firstWeight f + j) =
      W - 12 + j by omega]
    exact hWindow
  have hMaskBit : (windowMask n f).testBit (W - firstWeight f) = true := by
    rw [windowMask, Nat.testBit_mod_two_pow,
      decide_eq_true (show W - firstWeight f < lastWeight f + 1 - firstWeight f by omega),
      Bool.true_and]
    exact ones15_testBit hBit
  rw [hZero] at hMaskBit
  simp at hMaskBit

/-- Four large successors force a run of fifteen ones in a checked binary window
of a power of eleven. -/
theorem nine_shared_eleven_large_impossible {y z r t e W J P : ℕ}
    (hy : (2 : ℕ) ^ 226 ≤ y + 1) (hz : (2 : ℕ) ^ 226 ≤ z + 1)
    (hr : (2 : ℕ) ^ 226 ≤ r + 1) (ht : (2 : ℕ) ^ 226 ≤ t + 1)
    (hSuccProd : (y + 1) * (z + 1) * (r + 1) * (t + 1) = r * t * (4 * 2 ^ W * 11 ^ J * P))
    (hwLo : 2743 ≤ W) (hwHi : W ≤ 4933) (hjle : J ≤ e)
    (hPPos : 0 < P) (hCap : P ≤ 2 ^ 203) (hRaw : 122 * (y * z) = 1 + 11 ^ e) : False := by
  let N := (11 : ℕ) ^ J
  let T := (2 : ℕ) ^ W
  let Q := 488 * T * N * P
  have hNPos : 0 < N := Nat.pow_pos (by decide)
  have hTPos : 0 < T := Nat.pow_pos Nat.zero_lt_two
  have hTwo : 2 ≤ (2 : ℕ) ^ 226 := by decide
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
  have hDLe : (2 : ℕ) ^ 226 * D ≤ 2 ^ 226 + 1952 * T * N * P := by
    apply Nat.le_of_mul_le_mul_left (c := r * t) _ hrt
    calc
      _ = 2 ^ 226 * (r * t * D) := by ac_rfl
      _ = 2 ^ 226 * (r * t) + 122 * (2 ^ 226 * Δ) := by rw [hDeltaEq]; ring
      _ ≤ 2 ^ 226 * (r * t) + 122 * (4 * ((y + 1) * (z + 1) * (r + 1) * (t + 1))) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hDiff) _
      _ = _ := by rw [hSuccProd]; dsimp only [T, N]; ring
  have hScalePow : (2 : ℕ) ^ 226 * 2 ^ (W - 23) = T * 2 ^ 203 := by
    dsimp only [T]
    rw [← pow_add, ← pow_add, show 226 + (W - 23) = W + 203 by omega]
  have hdBound : d ≤ 1 + 1952 * 2 ^ (W - 23) := by
    apply Nat.le_of_mul_le_mul_left (c := (2 : ℕ) ^ 226 * N) _
      (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hNPos)
    calc
      _ = 2 ^ 226 * D := by rw [hd, Nat.mul_assoc]
      _ ≤ 2 ^ 226 + 1952 * T * N * P := hDLe
      _ ≤ 2 ^ 226 * N + 1952 * T * N * 2 ^ 203 :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hNPos) (Nat.mul_le_mul_left _ hCap)
      _ = 2 ^ 226 * N + 1952 * N * (T * 2 ^ 203) := by ac_rfl
      _ = _ := by rw [← hScalePow]; ring
  have hdWindow : d < (2 : ℕ) ^ (W - 12) := calc
    _ ≤ 1 + 1952 * 2 ^ (W - 23) := hdBound
    _ ≤ (1 + 1952) * 2 ^ (W - 23) := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right (Nat.pow_pos Nat.zero_lt_two) _
    _ < 2 ^ 11 * 2 ^ (W - 23) :=
      Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos Nat.zero_lt_two)
    _ = _ := by rw [← pow_add, show 11 + (W - 23) = W - 12 by omega]
  have hdT : d < T :=
    hdWindow.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le W 12))
  have hδLower : 30 * T ≤ (11 : ℕ) ^ δ := by
    have hLower : 488 * T ≤ (11 : ℕ) ^ δ + d :=
      hFinal ▸ Nat.le_mul_of_pos_right (488 * T) hPPos
    omega
  have hδUpper : (11 : ℕ) ^ δ < 2 ^ (W + 212) := calc
    _ < 488 * T * P := hFinal ▸ Nat.lt_add_of_pos_right hdPos
    _ ≤ 488 * T * 2 ^ 203 := Nat.mul_le_mul_left _ hCap
    _ = (488 * 2 ^ 203) * T := by ac_rfl
    _ < 2 ^ 212 * T := Nat.mul_lt_mul_of_pos_right (by decide +kernel) hTPos
    _ = _ := by dsimp only [T]; rw [← pow_add, Nat.add_comm]
  have hδLo : 795 ≤ δ := by
    by_contra! hBelow
    have hSmall : (11 : ℕ) ^ δ ≤ 11 ^ 794 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hLarge : 30 * (2 : ℕ) ^ 2743 ≤ (11 : ℕ) ^ δ :=
      (Nat.mul_le_mul_left 30 (Nat.pow_le_pow_right Nat.zero_lt_two hwLo)).trans hδLower
    exact (hSmall.trans_lt (by decide +kernel : (11 : ℕ) ^ 794 < 30 * 2 ^ 2743)).not_ge hLarge
  have hδHi : δ ≤ 1487 := by
    by_contra! hAbove
    have hLarge : (11 : ℕ) ^ 1488 ≤ 11 ^ δ :=
      Nat.pow_le_pow_right (by decide) hAbove
    have hSmall : (11 : ℕ) ^ δ < 2 ^ 5145 :=
      hδUpper.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    exact (hLarge.trans_lt hSmall).not_ge (by decide +kernel)
  have hn : (11 : ℕ) ^ δ ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  have hFirst : firstWeight ((11 : ℕ) ^ δ).log2 ≤ W := by
    have hLog := (Nat.log2_lt hn).mpr hδUpper
    exact max_le hwLo (by omega)
  have hLast : W ≤ lastWeight ((11 : ℕ) ^ δ).log2 := by
    have hPower : (2 : ℕ) ^ (W + 4) ≤ 11 ^ δ := calc
      _ = 16 * T := by dsimp only [T]; rw [pow_add, Nat.mul_comm]; rfl
      _ ≤ 30 * T := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := hδLower
    have hLog := (Nat.le_log2 hn).mpr hPower
    exact le_min hwHi (by omega)
  have hGap := residue_gap_of_zero_mask (windowMask_eq_zero hδLo hδHi) hFirst hLast
  have hResidueLt : (11 : ℕ) ^ δ % 2 ^ (W + 3) + d < 2 ^ (W + 3) :=
    (Nat.add_le_add_left hdWindow.le _).trans_lt hGap
  have hdLt : d < (2 : ℕ) ^ (W + 3) := (Nat.le_add_left _ _).trans_lt hResidueLt
  have hDvd : (2 : ℕ) ^ (W + 3) ∣ 11 ^ δ + d := by
    refine ⟨61 * P, ?_⟩
    rw [← hFinal, pow_add]
    dsimp only [T]
    ring
  have hRem := Nat.mod_eq_zero_of_dvd hDvd
  rw [Nat.add_mod, Nat.mod_eq_of_lt hdLt, Nat.mod_eq_of_lt hResidueLt] at hRem
  omega

#print axioms nine_shared_eleven_large_impossible

end OMA.Erdos1052Z11NineSharedElevenLarge
