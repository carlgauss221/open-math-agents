import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11SophieCofactorWeightObstruction

private theorem square_of_distance {l b : ℕ} :
    ∃ x ≤ l + b, x ^ 2 + 2 * b * l = l ^ 2 + b ^ 2 := by
  rcases le_or_gt b l with h | h
  · let x := l - b
    have hSum : x + b = l := Nat.sub_add_cancel h
    refine ⟨x, by omega, ?_⟩
    rw [← hSum]
    ring
  · let x := b - l
    have hSum : x + l = b := Nat.sub_add_cancel h.le
    refine ⟨x, by omega, ?_⟩
    rw [← hSum]
    ring

/-- The cofactor required by a successor link is too large at the given Sophie scale. -/
theorem sophie_cofactor_successor_impossible_of_scale {A d y r M b : ℕ}
    (hM : 4 ≤ M) (hb : 0 < b) (hd : (8 * b ^ 2 + 1 + b) ^ 2 + b ^ 2 < d)
    (hy : 3 ≤ y)
    (hyOdd : Odd y) (hrOdd : Odd r) (hSeed : d * y = A)
    (hShape : A = 2 * (b * M) ^ 2 + 2 * (b * M) + 1 ∨
      A + 2 * (b * M) = 2 * (b * M) ^ 2 + 1)
    (hLink : r ∣ y + 1) (hPow : M ∣ r + 1) : False := by
  obtain ⟨t, ht⟩ := hLink
  have htLo : 2 ≤ t := by
    have hyMod := Nat.odd_iff.mp hyOdd
    have hrMod := Nat.odd_iff.mp hrOdd
    by_contra! h
    rcases (show t = 0 ∨ t = 1 by omega) with ht' | ht'
    · rw [ht', mul_zero] at ht
      omega
    · rw [ht', mul_one] at ht
      omega
  let D := d * (t + 1)
  have hdD : d ∣ D := dvd_mul_right d (t + 1)
  have hLinkEq : A + D = d * t * (r + 1) := by
    change A + d * (t + 1) = _
    rw [← hSeed, show d * t * (r + 1) = d * (r * t) + d * t by ring, ← ht]
    ring
  have hDR : D * r ≤ 2 * A := by
    have hScale := Nat.mul_le_mul_left (d * r) (show 2 * (t + 1) ≤ 3 * t by omega)
    have hSize := Nat.mul_le_mul_left d (show 3 * (y + 1) ≤ 4 * y by omega)
    have hBound : 2 * (D * r) ≤ 4 * A := calc
      _ = d * r * (2 * (t + 1)) := by dsimp only [D]; ring
      _ ≤ d * r * (3 * t) := hScale
      _ = d * (3 * (y + 1)) := by rw [ht]; ring
      _ ≤ d * (4 * y) := hSize
      _ = _ := by rw [← hSeed]; ring
    omega
  have hAOne : A ≡ 1 [MOD M] := by
    have hMZero : M ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl M)
    have hTerm := ((hMZero.mul_left b).pow 2).mul_left 2
    have hLinear := (hMZero.mul_left b).mul_left 2
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hTerm hLinear
    rcases hShape with h | h
    · rw [h]
      simpa only [zero_add] using (hTerm.add hLinear).add_right 1
    · apply Nat.ModEq.add_right_cancel' (2 * (b * M))
      rw [h]
      exact (hTerm.add_right 1).trans (by simpa only [add_zero] using (hLinear.add_left 1).symm)
  have hDiv : M ∣ D + 1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    rw [Nat.add_comm D 1]
    apply (hAOne.add_right D).symm.trans
    exact Nat.modEq_zero_iff_dvd.mpr (hLinkEq.symm ▸ hPow.trans (dvd_mul_left _ _))
  obtain ⟨l, hl⟩ := hDiv
  have hR : 3 * M ≤ 4 * r := by
    have := Nat.le_of_dvd (Nat.succ_pos r) hPow
    omega
  have hDSize : 3 * (M * D) ≤ 8 * A := calc
    _ = (3 * M) * D := by ring
    _ ≤ (4 * r) * D := Nat.mul_le_mul_right D hR
    _ = 4 * (D * r) := by ring
    _ ≤ _ := by omega
  have hQ : 3 ≤ b * M :=
    (show 3 ≤ M by omega).trans (Nat.le_mul_of_pos_left M hb)
  have hALo : 2 * (b * M) + 1 ≤ (b * M) ^ 2 := by
    have hMul := Nat.mul_le_mul_right (b * M) hQ
    rw [← pow_two] at hMul
    omega
  have hASize : A ≤ 3 * (b * M) ^ 2 := hShape.elim (by omega) (by omega)
  have hMPos : 0 < M := by omega
  have hMSq : M ≤ M ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left M hMPos
  have hLSize : l ≤ 8 * b ^ 2 + 1 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3) (pow_pos hMPos 2))
    calc
      (3 * M ^ 2) * l = 3 * (M * (D + 1)) := by rw [hl]; ring
      _ = 3 * (M * D) + 3 * M := by ring
      _ ≤ 8 * (3 * (b * M) ^ 2) + 3 * M ^ 2 :=
        Nat.add_le_add (hDSize.trans (Nat.mul_le_mul_left 8 hASize)) (Nat.mul_le_mul_left 3 hMSq)
      _ = (3 * M ^ 2) * (8 * b ^ 2 + 1) := by ring
  have hBound : (l + b) ^ 2 + b ^ 2 < d := calc
    _ ≤ (8 * b ^ 2 + 1 + b) ^ 2 + b ^ 2 :=
      Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right hLSize b) 2) _
    _ < d := hd
  have hLM : M * l ≡ 1 [MOD d] := by
    rw [← hl]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hdD).add_right 1
  have hAZ : A * l ^ 2 ≡ 0 [MOD d] := by
    have hdA : d ∣ A := hSeed ▸ dvd_mul_right d y
    simpa only [zero_mul] using (Nat.modEq_zero_iff_dvd.mpr hdA).mul_right (l ^ 2)
  have hSquare : 2 * b ^ 2 * (M * l) ^ 2 ≡ 2 * b ^ 2 [MOD d] := by
    simpa only [one_pow, mul_one] using (hLM.pow 2).mul_left (2 * b ^ 2)
  have hLinear : 2 * b * (M * l) * l ≡ 2 * b * l [MOD d] := by
    simpa only [mul_one] using (hLM.mul_left (2 * b)).mul_right l
  have hImpossible {x : ℕ} (hx : 0 < x) (hxUpper : x < d) (hxDvd : d ∣ x) : False :=
    hxUpper.not_ge (Nat.le_of_dvd hx hxDvd)
  have hbPos : 0 < b ^ 2 := Nat.pow_pos hb
  rcases hShape with h | h
  · have hPoly := (hSquare.add hLinear).add_right (l ^ 2)
    have hLhs : 2 * b ^ 2 * (M * l) ^ 2 + 2 * b * (M * l) * l + l ^ 2 = A * l ^ 2 := by
      rw [h]
      ring
    have hRhs : 2 * b ^ 2 + 2 * b * l + l ^ 2 = (l + b) ^ 2 + b ^ 2 := by ring
    rw [hLhs, hRhs] at hPoly
    exact hImpossible (by omega) hBound
      (Nat.modEq_zero_iff_dvd.mp (hPoly.symm.trans hAZ))
  · obtain ⟨x, hx, hxEq⟩ := square_of_distance (l := l) (b := b)
    have hPoly := hAZ.add hLinear
    have hLeft : A * l ^ 2 + 2 * b * (M * l) * l = 2 * b ^ 2 * (M * l) ^ 2 + l ^ 2 := calc
      _ = (A + 2 * (b * M)) * l ^ 2 := by ring
      _ = _ := by rw [h]; ring
    rw [hLeft, zero_add] at hPoly
    have hRem := (hSquare.add_right (l ^ 2)).symm.trans hPoly
    have hxRewrite : (x ^ 2 + b ^ 2) + 2 * b * l = 2 * b ^ 2 + l ^ 2 := by omega
    have hxMod : x ^ 2 + b ^ 2 ≡ 0 [MOD d] := by
      apply Nat.ModEq.add_right_cancel' (2 * b * l)
      rw [hxRewrite, zero_add]
      exact hRem
    have hxUpper := (Nat.add_le_add_right (Nat.pow_le_pow_left hx 2) (b ^ 2)).trans_lt hBound
    exact hImpossible (by omega) hxUpper
      (Nat.modEq_zero_iff_dvd.mp hxMod)

/-- A Sophie block with a cofactor of at least 64 bits cannot have a
successor link at the indicated power of two. -/
theorem sophie_cofactor_successor_impossible {A d y r M : ℕ}
    (hM : 4 ≤ M) (hd : (2 : ℕ) ^ 64 ≤ d) (hy : 3 ≤ y)
    (hyOdd : Odd y) (hrOdd : Odd r) (hSeed : d * y = A)
    (hShape : A = 2 * (16384 * M) ^ 2 + 2 * (16384 * M) + 1 ∨
      A + 2 * (16384 * M) = 2 * (16384 * M) ^ 2 + 1)
    (hLink : r ∣ y + 1) (hPow : M ∣ r + 1) : False := by
  have hScale : (8 * (16384 : ℕ) ^ 2 + 1 + 16384) ^ 2 + 16384 ^ 2 < 2 ^ 64 := by
    decide +kernel
  exact sophie_cofactor_successor_impossible_of_scale hM (by decide) (hScale.trans_le hd)
    hy hyOdd hrOdd hSeed hShape hLink hPow

#print axioms sophie_cofactor_successor_impossible_of_scale
#print axioms sophie_cofactor_successor_impossible

end OMA.Erdos1052Z11SophieCofactorWeightObstruction
