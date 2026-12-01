import Erdos1052Z11FarShortElevenSlices
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11SixLargeHighElevenUnlinkedResidues

open OMA.Erdos1052Z11FarShortElevenSeedShapes (all_of_slices)

set_option maxRecDepth 30000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 5000

private def shapeModulus (e : ℕ) : ℕ :=
  122 * (4 * (e / 2))

private def correctionResidue (e inv : ℕ) : ℕ :=
  (123 * inv) % shapeModulus e

private def correctionCap (a : ℕ) : ℕ :=
  (1 + 122 * 10 ^ 180) / 11 ^ a

private def correctionCount (e a inv : ℕ) : ℕ :=
  if correctionResidue e inv ≤ correctionCap a then
    (correctionCap a - correctionResidue e inv) / shapeModulus e + 1
  else 0

private def candidate (e a inv i : ℕ) : ℕ :=
  (11 ^ a * (shapeModulus e * i + correctionResidue e inv) - 1) / 122

private def candidateCheck (e a inv i : ℕ) : Bool :=
  decide (¬candidate e a inv i ∣ (1 + 11 ^ e) / 122)

private theorem checked838 :
    (List.range (correctionCount 838 167 15139)).all (candidateCheck 838 167 15139) = true := by
  apply all_of_slices (size := 128) (parts := 6)
  · decide
  · decide +kernel
  · intro i hi
    interval_cases i <;> decide +kernel

private theorem checked842 :
    (List.range (correctionCount 842 171 32707)).all (candidateCheck 842 171 32707) = true := by
  decide +kernel

private theorem impossible_of_checked_row {e d a inv : ℕ}
    (hM : 0 < shapeModulus e)
    (hInv : 11 ^ a * inv ≡ 1 [MOD shapeModulus e])
    (hRows : (List.range (correctionCount e a inv)).all (candidateCheck e a inv) = true)
    (hd : d ≤ 10 ^ 180) (hDvd : d ∣ (1 + 11 ^ e) / 122)
    (hMod : d ≡ 1 [MOD 4 * (e / 2)]) (hPower : 11 ^ a ∣ 1 + 122 * d) : False := by
  obtain ⟨c, hEq⟩ := hPower
  have hCap : c ≤ correctionCap a := by
    unfold correctionCap
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < (11 : ℕ)))).mpr
    calc
      c * 11 ^ a = 11 ^ a * c := Nat.mul_comm _ _
      _ = 1 + 122 * d := hEq.symm
      _ ≤ 1 + 122 * 10 ^ 180 := Nat.add_le_add_left (Nat.mul_le_mul_left 122 hd) 1
  have hRaw : (1 + 122 * d) ≡ 123 [MOD shapeModulus e] :=
    (hMod.mul_left' 122).add_left 1
  have hcRaw : 11 ^ a * c ≡ 123 [MOD shapeModulus e] := hEq ▸ hRaw
  have hLeft : c ≡ (11 ^ a * inv) * c [MOD shapeModulus e] := by
    simpa only [one_mul] using (hInv.mul_right c).symm
  rw [show (11 ^ a * inv) * c = (11 ^ a * c) * inv by ac_rfl] at hLeft
  have hResidue : c % shapeModulus e = correctionResidue e inv :=
    hLeft.trans (hcRaw.mul_right inv)
  have hRlo : correctionResidue e inv ≤ correctionCap a := by
    rw [← hResidue]
    exact (Nat.mod_le _ _).trans hCap
  let i := c / shapeModulus e
  have hDecomp : shapeModulus e * i + correctionResidue e inv = c := by
    rw [← hResidue]
    exact Nat.div_add_mod c (shapeModulus e)
  have hi : i < correctionCount e a inv := by
    rw [correctionCount, if_pos hRlo]
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le hM).mpr
    rw [Nat.mul_comm i]
    omega
  have hRecover : candidate e a inv i = d := by
    unfold candidate
    rw [hDecomp, ← hEq, show (1 + 122 * d) - 1 = 122 * d by omega]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < (122 : ℕ))
  have hChecked := List.all_eq_true.mp hRows i (List.mem_range.mpr hi)
  have hNotDvd : ¬candidate e a inv i ∣ (1 + 11 ^ e) / 122 := of_decide_eq_true hChecked
  rw [hRecover] at hNotDvd
  exact hNotDvd hDvd

private theorem power_exponent_lower {e j a : ℕ}
    (hCut : 244 * 11 ^ (a - 1) * 10 ^ 697 < 11 ^ e)
    (hBudget : 11 ^ e ≤ 244 * 11 ^ j * 10 ^ 697) : a ≤ j := by
  by_contra! h
  have hPow : (11 : ℕ) ^ j ≤ 11 ^ (a - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hUpper : 244 * 11 ^ j * 10 ^ 697 ≤ 244 * 11 ^ (a - 1) * 10 ^ 697 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPow)
  exact hCut.not_ge (hBudget.trans hUpper)

/-- The minimum allowed power of eleven gives an exhaustive residue check. -/
theorem high_eleven_unlinked_seed_product_impossible {e d j : ℕ}
    (he : e = 838 ∨ e = 842) (hd : d ≤ 10 ^ 180)
    (hDvd : d ∣ (1 + 11 ^ e) / 122) (hMod : d ≡ 1 [MOD 4 * (e / 2)])
    (hj : 11 ^ j ∣ 1 + 122 * d) (hBudget : 11 ^ e ≤ 244 * 11 ^ j * 10 ^ 697) : False := by
  rcases he with rfl | rfl
  · have hLower : 167 ≤ j := power_exponent_lower (e := 838) (by decide +kernel) hBudget
    exact impossible_of_checked_row (by decide) (by decide +kernel) checked838
      hd hDvd hMod ((pow_dvd_pow 11 hLower).trans hj)
  · have hLower : 171 ≤ j := power_exponent_lower (e := 842) (by decide +kernel) hBudget
    exact impossible_of_checked_row (by decide) (by decide +kernel) checked842
      hd hDvd hMod ((pow_dvd_pow 11 hLower).trans hj)

#print axioms high_eleven_unlinked_seed_product_impossible

end OMA.Erdos1052Z11SixLargeHighElevenUnlinkedResidues
