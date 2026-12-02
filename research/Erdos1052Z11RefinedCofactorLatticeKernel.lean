import Erdos1052Z11RefinedCofactorLatticeChecks
import Erdos1052Z11DividedLatticeKernelEarly
import Batteries.Tactic.OpenPrivate

/-! Soundness of terminal lattice certificates with a large-eleven cofactor cap. -/

namespace OMA.Erdos1052Z11RefinedCofactorLatticeKernel

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeDataEarly
open OMA.Erdos1052Z11RefinedCofactorLatticeChecks
open OMA.Erdos1052Z11DividedLatticeChecks2974
  (checkTerminalCover2974 checkDividedTerminalInterval2974 dividedTerminalShiftCap2974)
open OMA.Erdos1052Z11DividedLatticeChecksEarly
  (checkEarlyDividedTerminalBand earlyDividedTerminalCoefficient)
open OMA.Erdos1052Z11DivideTerminalCongruencesEarly (divide_terminal_congruences_early)
open OMA.Erdos1052Z11HighElevenSeedSuccessorEarly (earlyLargeElevenWeightFloor)
open private checked_cover_find no_divided_zero_residue checked_interval_excludes
  from Erdos1052Z11DividedLatticeKernel2974

private theorem divided_cofactor_le {e w lo high q s u : ℕ} (hHigh : 0 < high)
    (hq : q = 11 ^ lo * u) (hSource : q * s * (11 ^ high - 1) ≤ earlyTerminalSeedQuotient e w) :
    s * u ≤ refinedCofactorCap e w lo high := by
  have hD : 0 < (11 : ℕ) ^ lo := Nat.pow_pos (by decide)
  have hFactor : 0 < (11 : ℕ) ^ high - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow hHigh.ne' (by decide))
  unfold refinedCofactorCap
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hD hFactor)).mpr
  calc
    (s * u) * (11 ^ lo * (11 ^ high - 1)) = q * s * (11 ^ high - 1) := by rw [hq]; ac_rfl
    _ ≤ earlyTerminalSeedQuotient e w := hSource

private theorem refined_shift_bound {j s u v correctionCap cofactorCap : ℕ}
    {row : DividedTerminalInterval2974} (hs : 0 < s) (hu : 0 < u)
    (hFirst : 0 < row.first) (huLo : row.first ≤ u) (huHi : u ≤ row.last)
    (hsBound : s ≤ smallElevenSeedProductCap2974 j) (hCofactor : s * u ≤ cofactorCap)
    (hProduct : v * u ≤ correctionCap) :
    |if j = 0 then -(v : ℤ) else (s : ℤ) * u - v| ≤
      (refinedIntervalShiftCap j correctionCap cofactorCap row : ℤ) := by
  have hvLo : v ≤ correctionCap / row.first :=
    (Nat.le_div_iff_mul_le hFirst).mpr ((Nat.mul_le_mul_left v huLo).trans hProduct)
  have hvCap : v ≤ refinedIntervalShiftCap j correctionCap cofactorCap row :=
    (hvLo.trans (le_max_right 1 _)).trans (le_max_left _ _)
  have hvZ : (v : ℤ) ≤ (refinedIntervalShiftCap j correctionCap cofactorCap row : ℤ) := by
    exact_mod_cast hvCap
  by_cases hj : j = 0
  · rw [if_pos hj, abs_neg, abs_of_nonneg (Int.natCast_nonneg v)]
    exact hvZ
  · have hsCap : s * u ≤ refinedIntervalShiftCap j correctionCap cofactorCap row := by
      unfold refinedIntervalShiftCap
      rw [if_neg hj]
      exact (le_min (Nat.mul_le_mul hsBound huHi) hCofactor).trans (le_max_right _ _)
    have hsZ : (s : ℤ) * u ≤ (refinedIntervalShiftCap j correctionCap cofactorCap row : ℤ) := by
      exact_mod_cast hsCap
    have hNonneg : 0 ≤ (s : ℤ) * u := by exact_mod_cast (Nat.mul_pos hs hu).le
    have hvNonneg : 0 ≤ (v : ℤ) := Int.natCast_nonneg _
    rw [if_neg hj, abs_le]
    constructor <;> omega

/-- The earlier centered interval proof applies with the refined shift radius. -/
private theorem checked_refined_interval_excludes
    {j A H M productCap correctionCap cofactorCap t u : ℕ}
    {B shift : ℤ} {row : DividedTerminalInterval2974}
    (hCheck : checkRefinedCofactorInterval j A B H M productCap correctionCap cofactorCap row = true)
    (hFirst : 0 < row.first) (ht : 0 < t) (hu : 0 < u) (huHi : u ≤ row.last)
    (hProduct : t * u ≤ productCap)
    (hShift : |shift| ≤ (refinedIntervalShiftCap j correctionCap cofactorCap row : ℤ))
    (hCong : Int.ModEq (M : ℤ) ((A : ℤ) * ((t : ℤ) * u) + B * u + shift) (H : ℤ)) : False := by
  let S := refinedIntervalShiftCap j correctionCap cofactorCap row
  have hS : 1 ≤ S := (le_max_left 1 _).trans (le_max_left _ _)
  have hRadius : dividedTerminalShiftCap2974 0 (S * row.first) row = S := by
    rw [dividedTerminalShiftCap2974, if_pos rfl, Nat.mul_div_cancel _ hFirst,
      max_eq_right hS, max_eq_left (Nat.zero_le S)]
  have hChecked : checkDividedTerminalInterval2974 0 A B H M productCap (S * row.first) row = true := by
    simpa only [checkRefinedCofactorInterval, checkDividedTerminalInterval2974, hRadius] using hCheck
  exact checked_interval_excludes hChecked ht hu huHi hProduct (by simpa only [hRadius] using hShift) hCong

/-- A refined row excludes both sources of the required large eleven successor. -/
theorem refined_cofactor_lattice_row_excludes {e k j w W11 q t s : ℕ}
    {row : DividedTerminalWeightRow2974}
    (hRow : checkRefinedCofactorLatticeRow e k j row = true) (hWeight : row.weight = w)
    (hq : 0 < q) (ht : 0 < t) (hqBound : q ≤ earlyTerminalOddPartCap e w)
    (hProduct : t * q ≤ earlyTerminalCorrectionProductCap e w)
    (hDvd : q ∣ earlyTerminalSeedQuotient e w + t)
    (hs : 0 < s) (hsBound : s ≤ smallElevenSeedProductCap2974 j) (hsOne : j = 0 → s = 1)
    (hSmall : 2 ^ (4930 - w) * 11 ^ W11 ≤ 2 ^ 14 * 10 ^ 503)
    (hBudget : ∀ Wcap rcap, W11 ≤ Wcap → padicValNat 11 q ≤ rcap →
      let a := earlyLargeElevenWeightFloor e k j Wcap rcap
      11 ^ a ∣ earlyTerminalSeedQuotient e w + t ∨
        (q * s * (11 ^ a - 1) ≤ earlyTerminalSeedQuotient e w ∧
          Int.ModEq (11 ^ a) ((2 ^ w : ℤ) * ((t : ℤ) * (q : ℤ)) -
            (earlyTerminalSeedRemainder e w : ℤ) * (q : ℤ) + (s : ℤ) * (q : ℤ) - (t : ℤ))
            (earlyTerminalSeedQuotient e w : ℤ))) : False := by
  subst w
  simp only [checkRefinedCofactorLatticeRow, Bool.and_eq_true, decide_eq_true_eq] at hRow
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
  let high := earlyLargeElevenWeightFloor e k j row.smallElevenCap band.last
  let rawH := earlyTerminalSeedQuotient e row.weight
  let rawV := earlyTerminalCorrectionProductCap e row.weight
  cases hIntervals : band.intervals with
  | none =>
    have hEarly : checkEarlyDividedTerminalBand e k j row.weight row.smallElevenCap band = true := by
      simpa only [checkRefinedCofactorBand, hIntervals] using hBand
    have hNo : rawV / 11 ^ band.first < earlyTerminalCorrectionResidue e row.weight band.first ∨
        rawH + max rawV 1 < 11 ^ high := by
      simp only [checkEarlyDividedTerminalBand, hIntervals, Bool.and_eq_true, decide_eq_true_eq] at hEarly
      exact hEarly.2
    rcases hNo with hResidue | hSize
    · obtain ⟨_, _, _, _, _, _, _, _, ht0, _, _⟩ := hDivide
      exact hResidue.not_ge ht0
    · rcases hHigh with hSource | ⟨hSourceBound, _⟩
      · have htLe : t ≤ rawV := by
          simpa only [Nat.mul_one] using (Nat.mul_le_mul_left t (Nat.succ_le_of_lt hq)).trans hProduct
        have hPos : 0 < rawH + t := ht.trans_le (Nat.le_add_left _ _)
        exact hSize.not_ge ((Nat.le_of_dvd hPos hSource).trans
          (Nat.add_le_add_left (htLe.trans (le_max_left _ _)) _))
      · have hLower : (11 : ℕ) ^ high - 1 ≤ rawH :=
          (Nat.le_mul_of_pos_left _ (Nat.mul_pos hq hs)).trans hSourceBound
        exact hSize.not_ge ((Nat.le_add_of_sub_le hLower).trans
          (Nat.add_le_add_left (le_max_right _ _) _))
  | some intervals =>
    obtain ⟨u, v, hQU, _, hu, huQ, htu, hvu, _, hDividedDvd, hDividedCong⟩ := hDivide
    let D : ℕ := 11 ^ band.first
    let A : ℕ := 2 ^ row.weight
    let H := earlyTerminalDividedQuotient e row.weight band.first
    let M : ℕ := 11 ^ (high - band.first)
    let V := rawV / D
    let C := rawV / D ^ 2
    let Z := refinedCofactorCap e row.weight band.first high
    let B := earlyDividedTerminalCoefficient e j row.weight
    have ⟨hExponent, hHighPos, hGap, hCover⟩ :
        band.first ≤ high ∧ 0 < high ∧ C < (M - H % M) % M ∧
          checkTerminalCover2974 DividedTerminalInterval2974.first DividedTerminalInterval2974.last
            (checkRefinedCofactorInterval j A B H M V C Z)
            (refinedIntervalCap e row.weight band.first high + 1) 1 intervals = true := by
      simpa only [checkRefinedCofactorBand, hIntervals, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hBand
    rcases hHigh with hSource | ⟨hSourceBound, hSource⟩
    · have hv : v ≤ C := by
        simpa only [Nat.mul_one] using (Nat.mul_le_mul_left v (Nat.succ_le_of_lt hu)).trans hvu
      exact no_divided_zero_residue (Nat.pow_pos (by decide)) hGap hv (hDividedDvd hExponent hSource)
    · have hSU : s * u ≤ Z := divided_cofactor_le hHighPos hQU hSourceBound
      have huZ : u ≤ Z := (Nat.le_mul_of_pos_left u hs).trans hSU
      have huCap : u ≤ refinedIntervalCap e row.weight band.first high := le_min huQ huZ
      obtain ⟨interval, hFirst, huLo, huHi, hInterval⟩ :=
        checked_cover_find hCover (Nat.succ_le_of_lt hu) (Nat.lt_succ_iff.mpr huCap)
      let shift : ℤ := if j = 0 then -(v : ℤ) else (s : ℤ) * u - v
      have hShift := refined_shift_bound hs hu hFirst huLo huHi hsBound hSU hvu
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
      exact checked_refined_interval_excludes hInterval hFirst ht hu huHi htu hShift
        (by simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using hCong)

#print axioms refined_cofactor_lattice_row_excludes

end OMA.Erdos1052Z11RefinedCofactorLatticeKernel
