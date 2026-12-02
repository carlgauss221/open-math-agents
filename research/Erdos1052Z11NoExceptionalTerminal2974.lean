import Erdos1052Z11SingleNonseedWeightCut2974AtTwenty
import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11NoExceptionalTerminal2974

open OMA.Erdos1052Z11SingleNonseedWeightCut2974AtTwenty (elevenSeed2974)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 11000

private def exceptionalExterior : ℕ := 2 ^ 5111 * 14641 - 1

private def leastComplement : ℕ :=
  exceptionalExterior - elevenSeed2974 % exceptionalExterior + exceptionalExterior * 11301

private def complementQuotient : ℕ := (elevenSeed2974 + leastComplement) / exceptionalExterior
private def residueMultiplier : ℕ := 371948
private def negativeComplement : ℕ :=
  exceptionalExterior - (residueMultiplier * leastComplement) % exceptionalExterior
private def scaledQuotient : ℕ := (residueMultiplier * complementQuotient) % exceptionalExterior

private theorem complement_congruences :
    17844 < exceptionalExterior ∧ leastComplement < exceptionalExterior * 17844 ∧
      leastComplement % 17844 = 1 ∧ exceptionalExterior ∣ elevenSeed2974 + leastComplement := by
  decide +kernel

private theorem multiplier_bounds :
    elevenSeed2974 < (exceptionalExterior * 318133 - 1) * leastComplement ∧
      elevenSeed2974 <
        (2 * exceptionalExterior - 1) * (leastComplement + exceptionalExterior * 17844 * 100741) := by
  decide +kernel

private theorem residue_checks :
    exceptionalExterior ∣ negativeComplement + residueMultiplier * leastComplement ∧
      0 < scaledQuotient ∧
      scaledQuotient + negativeComplement * 318132 + residueMultiplier * 17844 * 100740 <
        exceptionalExterior := by
  decide +kernel

/-- The remaining exceptional successor cannot be supplied by an eleven-seed divisor. -/
theorem no_exceptional_terminal_at_2974 {r y d : ℕ}
    (hr : r + 1 = 2 ^ 5111 * 14641) (hrPrime : r.Prime) (hOrder : r < y)
    (hLink : r ∣ y + 1) (hProduct : elevenSeed2974 = y * d)
    (hdMod : d % 17844 = 1) : False := by
  have hrEq : r = exceptionalExterior := by
    unfold exceptionalExterior
    rw [← hr, Nat.add_sub_cancel]
  subst r
  obtain ⟨hModLt, hLeastLt, hLeastMod, hLeastDiv⟩ := complement_congruences
  have hdResidue : exceptionalExterior ∣ elevenSeed2974 + d := by
    simpa only [hProduct, Nat.add_mul, one_mul] using hLink.mul_right d
  have hSumMod : elevenSeed2974 + d ≡ elevenSeed2974 + leastComplement
      [MOD exceptionalExterior] :=
    hdResidue.modEq_zero_nat.trans hLeastDiv.zero_modEq_nat
  have hModR : d ≡ leastComplement [MOD exceptionalExterior] := hSumMod.add_left_cancel'
  have hModL : d ≡ leastComplement [MOD 17844] := hdMod.trans hLeastMod.symm
  have hCoprime : exceptionalExterior.Coprime 17844 := hrPrime.coprime_iff_not_dvd.mpr fun hd =>
    hModLt.not_ge (Nat.le_of_dvd (by decide) hd)
  have hBoth : d ≡ leastComplement [MOD exceptionalExterior * 17844] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hCoprime).mp ⟨hModR, hModL⟩
  have hdRem : d % (exceptionalExterior * 17844) = leastComplement := calc
    _ = leastComplement % (exceptionalExterior * 17844) := hBoth
    _ = leastComplement := Nat.mod_eq_of_lt hLeastLt
  let k := d / (exceptionalExterior * 17844)
  have hdEq : d = leastComplement + exceptionalExterior * 17844 * k := by
    rw [← hdRem]
    exact (Nat.mod_add_div d (exceptionalExterior * 17844)).symm
  have hdLo : leastComplement ≤ d := by
    rw [hdEq]
    exact Nat.le_add_right _ _
  obtain ⟨h, hh⟩ := hLink
  have hTwo : 2 ≤ h := by
    by_contra! hSmall
    have hMul : exceptionalExterior * h ≤ exceptionalExterior := by
      simpa only [Nat.mul_one] using
        Nat.mul_le_mul_left exceptionalExterior (show h ≤ 1 by omega)
    rw [← hh] at hMul
    exact hOrder.not_ge ((Nat.le_succ y).trans hMul)
  have hyLo : 2 * exceptionalExterior - 1 ≤ y := by
    apply Nat.sub_le_iff_le_add.mpr
    rw [hh, Nat.mul_comm 2 exceptionalExterior]
    exact Nat.mul_le_mul_left exceptionalExterior hTwo
  obtain ⟨hUpperH, hUpperK⟩ := multiplier_bounds
  have hhHi : h ≤ 318132 := by
    by_contra! hLarge
    have hMul := Nat.mul_le_mul_left exceptionalExterior (show 318133 ≤ h by omega)
    rw [← hh] at hMul
    have hyHigh : exceptionalExterior * 318133 - 1 ≤ y := Nat.sub_le_iff_le_add.mpr hMul
    exact hUpperH.not_ge (hProduct.symm ▸ Nat.mul_le_mul hyHigh hdLo)
  have hkHi : k ≤ 100740 := by
    by_contra! hLarge
    have hdHigh : leastComplement + exceptionalExterior * 17844 * 100741 ≤ d := by
      rw [hdEq]
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (show 100741 ≤ k by omega)) _
    exact hUpperK.not_ge (hProduct.symm ▸ Nat.mul_le_mul hyLo hdHigh)
  have hQuotient : exceptionalExterior * complementQuotient = elevenSeed2974 + leastComplement :=
    Nat.mul_div_cancel' hLeastDiv
  have hRelation : complementQuotient + 17844 * k = h * d := by
    apply Nat.eq_of_mul_eq_mul_left hrPrime.pos
    calc
      exceptionalExterior * (complementQuotient + 17844 * k) =
          (elevenSeed2974 + leastComplement) + exceptionalExterior * 17844 * k := by
            rw [Nat.mul_add, ← Nat.mul_assoc, hQuotient]
      _ = elevenSeed2974 + d := by rw [hdEq, Nat.add_assoc]
      _ = (y + 1) * d := by rw [hProduct, Nat.add_mul, Nat.one_mul]
      _ = exceptionalExterior * (h * d) := by rw [hh, Nat.mul_assoc]
  obtain ⟨hNegDvd, hScaledPos, hSmallGap⟩ := residue_checks
  have hModD : residueMultiplier * d ≡ residueMultiplier * leastComplement
      [MOD exceptionalExterior] :=
    hModR.mul_left residueMultiplier
  have hZero : (negativeComplement + residueMultiplier * d) * h ≡ 0 [MOD exceptionalExterior] :=
    by simpa only [zero_mul] using
      (((hModD.add_left negativeComplement).trans hNegDvd.modEq_zero_nat).mul_right h)
  have hScaledRel : residueMultiplier * complementQuotient + residueMultiplier * 17844 * k =
      residueMultiplier * (h * d) := calc
    _ = residueMultiplier * (complementQuotient + 17844 * k) := by
      rw [Nat.mul_add, Nat.mul_assoc residueMultiplier 17844 k]
    _ = _ := congrArg (fun v => residueMultiplier * v) hRelation
  have hAffine : residueMultiplier * complementQuotient + negativeComplement * h +
      residueMultiplier * 17844 * k = (negativeComplement + residueMultiplier * d) * h := by
    calc
      _ = (residueMultiplier * complementQuotient + residueMultiplier * 17844 * k) +
          negativeComplement * h := by ac_rfl
      _ = _ := by rw [hScaledRel]; ring
  have hResidue : scaledQuotient + negativeComplement * h + residueMultiplier * 17844 * k ≡ 0
      [MOD exceptionalExterior] := by
    have hModC : scaledQuotient ≡ residueMultiplier * complementQuotient [MOD exceptionalExterior] :=
      Nat.mod_modEq _ _
    have hSum := (hModC.add_right (negativeComplement * h)).add_right (residueMultiplier * 17844 * k)
    rw [hAffine] at hSum
    exact hSum.trans hZero
  have hPos : 0 < scaledQuotient + negativeComplement * h + residueMultiplier * 17844 * k :=
    hScaledPos.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hBound : scaledQuotient + negativeComplement * h + residueMultiplier * 17844 * k ≤
      scaledQuotient + negativeComplement * 318132 + residueMultiplier * 17844 * 100740 :=
    Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left negativeComplement hhHi) scaledQuotient)
      (Nat.mul_le_mul_left (residueMultiplier * 17844) hkHi)
  exact (hBound.trans_lt hSmallGap).not_ge (Nat.le_of_dvd hPos (Nat.modEq_zero_iff_dvd.mp hResidue))

#print axioms no_exceptional_terminal_at_2974

end OMA.Erdos1052Z11NoExceptionalTerminal2974
