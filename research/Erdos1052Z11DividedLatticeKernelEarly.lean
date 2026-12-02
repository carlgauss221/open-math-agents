import Erdos1052Z11DividedLatticeChecksEarly
import Erdos1052Z11DivideTerminalCongruencesEarly
import Erdos1052Z11DividedLatticeKernel2974
import Batteries.Tactic.OpenPrivate

/-! Soundness of the divided terminal lattice at the early eleven exponents. -/

namespace OMA.Erdos1052Z11DividedLatticeKernelEarly

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeDataEarly
open OMA.Erdos1052Z11DividedLatticeChecksEarly
open OMA.Erdos1052Z11DividedLatticeChecks2974 (checkTerminalCover2974 checkDividedTerminalInterval2974)
open OMA.Erdos1052Z11DivideTerminalCongruencesEarly (divide_terminal_congruences_early)
open OMA.Erdos1052Z11HighElevenSeedSuccessorEarly (earlyLargeElevenWeightFloor)
open private checked_cover_find no_divided_zero_residue interval_shift_bound checked_interval_excludes
  from Erdos1052Z11DividedLatticeKernel2974

/-- A checked row excludes both large eleven-weight sources for the terminal supplier. -/
theorem early_divided_terminal_row_excludes {e k j w W11 q t s : ℕ}
    {row : DividedTerminalWeightRow2974}
    (hRow : checkEarlyDividedTerminalRow e k j row = true) (hWeight : row.weight = w)
    (hq : 0 < q) (ht : 0 < t) (hqBound : q ≤ earlyTerminalOddPartCap e w)
    (hProduct : t * q ≤ earlyTerminalCorrectionProductCap e w)
    (hDvd : q ∣ earlyTerminalSeedQuotient e w + t)
    (hs : 0 < s) (hsBound : s ≤ smallElevenSeedProductCap2974 j) (hsOne : j = 0 → s = 1)
    (hSmall : 2 ^ (4930 - w) * 11 ^ W11 ≤ 2 ^ 14 * 10 ^ 503)
    (hBudget : ∀ Wcap rcap, W11 ≤ Wcap → padicValNat 11 q ≤ rcap →
      let a := earlyLargeElevenWeightFloor e k j Wcap rcap
      11 ^ a ∣ earlyTerminalSeedQuotient e w + t ∨
        (11 ^ a ≤ earlyTerminalSeedQuotient e w + 1 ∧
          Int.ModEq (11 ^ a) ((2 ^ w : ℤ) * ((t : ℤ) * (q : ℤ)) -
            (earlyTerminalSeedRemainder e w : ℤ) * (q : ℤ) + (s : ℤ) * (q : ℤ) - (t : ℤ))
            (earlyTerminalSeedQuotient e w : ℤ))) : False := by
  subst w
  simp only [checkEarlyDividedTerminalRow, Bool.and_eq_true, decide_eq_true_eq] at hRow
  obtain ⟨⟨hOddCap, hSmallGap⟩, hBands⟩ := hRow
  have hSmallCap : W11 ≤ row.smallElevenCap := by
    by_contra! hLt
    have hPow : (11 : ℕ) ^ (row.smallElevenCap + 1) ≤ 11 ^ W11 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact hSmallGap.not_ge ((Nat.mul_le_mul_left _ hPow).trans hSmall)
  have hTerminalCap : padicValNat 11 q ≤ row.terminalElevenCap := by
    by_contra! hLt
    have hPow : 11 ^ (row.terminalElevenCap + 1) ∣ q :=
      (padicValNat_dvd_iff_le_of_ne_one (by decide : (11 : ℕ) ≠ 1) hq.ne').mpr (by omega)
    exact hOddCap.not_ge ((Nat.le_of_dvd hq hPow).trans hqBound)
  obtain ⟨band, _, hLo, hHi, hBand⟩ :=
    checked_cover_find hBands (Nat.zero_le _) (Nat.lt_succ_iff.mpr hTerminalCap)
  have hPow : 11 ^ band.first ∣ q :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : (11 : ℕ) ≠ 1) hq.ne').mpr hLo
  have hDivide := divide_terminal_congruences_early hq hPow hDvd hProduct hqBound
  have hHigh := hBudget row.smallElevenCap band.last hSmallCap hHi
  simp only [checkEarlyDividedTerminalBand, Bool.and_eq_true, decide_eq_true_eq] at hBand
  obtain ⟨hExponent, hCheck⟩ := hBand
  cases hIntervals : band.intervals with
  | none =>
    let V := earlyTerminalCorrectionProductCap e row.weight
    let H := earlyTerminalSeedQuotient e row.weight
    let high := earlyLargeElevenWeightFloor e k j row.smallElevenCap band.last
    have hNo : V / 11 ^ band.first < earlyTerminalCorrectionResidue e row.weight band.first ∨
        H + max V 1 < 11 ^ high := by
      simpa only [hIntervals, decide_eq_true_eq] using hCheck
    rcases hNo with hResidue | hSize
    · obtain ⟨_, _, _, _, _, _, _, _, ht0, _, _⟩ := hDivide
      exact hResidue.not_ge ht0
    · rcases hHigh with hSource | ⟨hSourceBound, _⟩
      · have htLe : t ≤ V := by
          simpa only [Nat.mul_one] using (Nat.mul_le_mul_left t (Nat.succ_le_of_lt hq)).trans hProduct
        have hPos : 0 < H + t := ht.trans_le (Nat.le_add_left _ _)
        exact hSize.not_ge ((Nat.le_of_dvd hPos hSource).trans
          (Nat.add_le_add_left (htLe.trans (le_max_left _ _)) _))
      · exact hSize.not_ge (hSourceBound.trans (Nat.add_le_add_left (le_max_right _ _) _))
  | some intervals =>
    obtain ⟨u, v, _, _, hu, huQ, htu, hvu, _, hDividedDvd, hDividedCong⟩ := hDivide
    let D : ℕ := 11 ^ band.first
    let A : ℕ := 2 ^ row.weight
    let H := earlyTerminalDividedQuotient e row.weight band.first
    let M : ℕ := 11 ^ (earlyLargeElevenWeightFloor e k j row.smallElevenCap band.last - band.first)
    let Q := earlyTerminalOddPartCap e row.weight / D
    let V := earlyTerminalCorrectionProductCap e row.weight / D
    let C := earlyTerminalCorrectionProductCap e row.weight / D ^ 2
    let B := earlyDividedTerminalCoefficient e j row.weight
    have hLattice : C < (M - H % M) % M ∧
        checkTerminalCover2974 DividedTerminalInterval2974.first DividedTerminalInterval2974.last
          (checkDividedTerminalInterval2974 j A B H M V C) (Q + 1) 1 intervals = true := by
      simpa only [hIntervals, Bool.and_eq_true, decide_eq_true_eq] using hCheck
    rcases hHigh with hSource | ⟨_, hSource⟩
    · have hv : v ≤ C := by
        simpa only [Nat.mul_one] using (Nat.mul_le_mul_left v (Nat.succ_le_of_lt hu)).trans hvu
      exact no_divided_zero_residue (Nat.pow_pos (by decide)) hLattice.1 hv
        (hDividedDvd hExponent hSource)
    · obtain ⟨interval, hFirst, huLo, huHi, hInterval⟩ :=
        checked_cover_find hLattice.2 (Nat.succ_le_of_lt hu) (Nat.lt_succ_iff.mpr huQ)
      let shift : ℤ := if j = 0 then -(v : ℤ) else (s : ℤ) * u - v
      have hShift := interval_shift_bound hs hu hFirst huLo huHi hsBound hvu
      have hRewrite : (2 ^ row.weight : ℤ) * ((t : ℤ) * (u : ℤ)) -
          (earlyTerminalSeedRemainder e row.weight : ℤ) * (u : ℤ) +
          (s : ℤ) * (u : ℤ) - (v : ℤ) = (A : ℤ) * ((t : ℤ) * u) + B * u + shift := by
        by_cases hj : j = 0
        · rw [hsOne hj]
          simp only [A, B, shift, earlyDividedTerminalCoefficient, if_pos hj, Nat.cast_pow, Nat.cast_ofNat]
          ring
        · simp only [A, B, shift, earlyDividedTerminalCoefficient, if_neg hj, Nat.cast_pow, Nat.cast_ofNat]
          ring
      have hCong := hDividedCong hExponent hSource
      rw [hRewrite] at hCong
      exact checked_interval_excludes hInterval ht hu huHi htu hShift
        (by simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using hCong)

#print axioms early_divided_terminal_row_excludes

end OMA.Erdos1052Z11DividedLatticeKernelEarly
