import Erdos1052Z11DividedLatticeChecks2974
import Erdos1052Z11DivideTerminalCongruences2974
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring

/-! Soundness of the divided terminal lattice checks at exponent 2974. -/

namespace OMA.Erdos1052Z11DividedLatticeKernel2974

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11DividedLatticeChecks2974
open OMA.Erdos1052Z11DivideTerminalCongruences2974 (divide_terminal_congruences_at_2974)

private theorem checked_cover_find {α : Type} {first last : α → ℕ} {check : α → Bool}
    {stop next n : ℕ} {rows : List α}
    (hCheck : checkTerminalCover2974 first last check stop next rows = true)
    (hLo : next ≤ n) (hHi : n < stop) :
    ∃ row, next ≤ first row ∧ first row ≤ n ∧ n ≤ last row ∧ check row = true := by
  induction rows generalizing next with
  | nil =>
    have hn : next = stop := of_decide_eq_true hCheck
    omega
  | cons row rows ih =>
    simp only [checkTerminalCover2974, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hCheck
    obtain ⟨hFirst, hRange, hRow, hTail⟩ := hCheck
    by_cases h : n ≤ last row
    · exact ⟨row, hFirst.ge, hFirst.symm ▸ hLo, h, hRow⟩
    · obtain ⟨other, hNext, hLower, hUpper, hOther⟩ := ih hTail (by omega)
      exact ⟨other, by omega, hLower, hUpper, hOther⟩

private theorem mod_eq_centered (x : ℤ) (M : ℕ) :
    Int.ModEq (M : ℤ) x (centeredTerminalResidue2974 x M) := by
  simp only [centeredTerminalResidue2974]
  split
  · exact (Int.mod_modEq x (M : ℤ)).symm
  · exact (Int.sub_modulus_modEq_iff.mpr (Int.mod_modEq x (M : ℤ))).symm

private theorem not_mod_eq_of_gap {M x target : ℤ} (hPos : 0 < target - x)
    (hSmall : target - x < M) (hMod : Int.ModEq M x target) : False :=
  hSmall.not_ge (Int.le_of_dvd hPos hMod.dvd)

private theorem no_divided_zero_residue {H M v cap : ℕ} (hM : 0 < M)
    (hGap : cap < (M - H % M) % M) (hv : v ≤ cap) (hDvd : M ∣ H + v) : False := by
  have hNonzero : H % M ≠ 0 := by
    intro h
    simp [h] at hGap
  have hRemLt := Nat.mod_lt H hM
  have hDiffLt : M - H % M < M := by omega
  have hSum := Nat.le_mod_add_mod_of_dvd_add_of_not_dvd hDvd
    (fun h => hNonzero (Nat.dvd_iff_mod_eq_zero.mp h))
  have hvMod := (Nat.mod_le v M).trans hv
  rw [Nat.mod_eq_of_lt hDiffLt] at hGap
  omega

private theorem interval_shift_bound {j s u v correctionCap : ℕ}
    {row : DividedTerminalInterval2974} (hs : 0 < s) (hu : 0 < u)
    (hFirst : 0 < row.first) (huLo : row.first ≤ u) (huHi : u ≤ row.last)
    (hsBound : s ≤ smallElevenSeedProductCap2974 j) (hProduct : v * u ≤ correctionCap) :
    |if j = 0 then -(v : ℤ) else (s : ℤ) * u - v| ≤
      (dividedTerminalShiftCap2974 j correctionCap row : ℤ) := by
  have hvLo : v ≤ correctionCap / row.first :=
    (Nat.le_div_iff_mul_le hFirst).mpr ((Nat.mul_le_mul_left v huLo).trans hProduct)
  have hvCap : v ≤ dividedTerminalShiftCap2974 j correctionCap row :=
    (hvLo.trans (le_max_right 1 _)).trans (le_max_left _ _)
  have hvZ : (v : ℤ) ≤ (dividedTerminalShiftCap2974 j correctionCap row : ℤ) := by
    exact_mod_cast hvCap
  by_cases hj : j = 0
  · rw [if_pos hj, abs_neg, abs_of_nonneg (Int.natCast_nonneg v)]
    exact hvZ
  · have hsCap : s * u ≤ dividedTerminalShiftCap2974 j correctionCap row := by
      unfold dividedTerminalShiftCap2974
      rw [if_neg hj]
      exact (Nat.mul_le_mul hsBound huHi).trans (le_max_right _ _)
    have hsZ : (s : ℤ) * u ≤ (dividedTerminalShiftCap2974 j correctionCap row : ℤ) := by
      exact_mod_cast hsCap
    have hNonneg : 0 ≤ (s : ℤ) * u := by exact_mod_cast (Nat.mul_pos hs hu).le
    have hvNonneg : 0 ≤ (v : ℤ) := Int.natCast_nonneg _
    rw [if_neg hj, abs_le]
    constructor <;> omega

private theorem abs_mul_le_of_nonnegative {a x cap : ℤ} (hx : 0 ≤ x) (hCap : x ≤ cap) :
    |a * x| ≤ |a| * cap := by
  rw [abs_mul, abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_left hCap (abs_nonneg _)

set_option maxHeartbeats 2000000 in
private theorem checked_interval_excludes {j A H M productCap correctionCap t u : ℕ}
    {B shift : ℤ} {row : DividedTerminalInterval2974}
    (hCheck : checkDividedTerminalInterval2974 j A B H M productCap correctionCap row = true)
    (ht : 0 < t) (hu : 0 < u) (huHi : u ≤ row.last) (hProduct : t * u ≤ productCap)
    (hShift : |shift| ≤ (dividedTerminalShiftCap2974 j correctionCap row : ℤ))
    (hCong : Int.ModEq (M : ℤ) ((A : ℤ) * ((t : ℤ) * u) + B * u + shift) (H : ℤ)) : False := by
  let l : ℤ := row.multiplier
  let a := centeredTerminalResidue2974 (l * (A : ℤ)) M
  let b := centeredTerminalResidue2974 (l * B) M
  let shiftCap := dividedTerminalShiftCap2974 j correctionCap row
  let bound := row.multiplier * shiftCap + a.natAbs * productCap + b.natAbs * row.last
  let target := row.multiplier * H % M
  let product : ℤ := (t : ℤ) * u
  let witness := a * product + b * (u : ℤ) + l * shift
  have ⟨hl, hLow, hHigh⟩ : 0 < row.multiplier ∧ bound < target ∧ bound < M - target :=
    of_decide_eq_true hCheck
  have hlZ : (0 : ℤ) < l := by dsimp only [l]; exact_mod_cast hl
  have ha : Int.ModEq (M : ℤ) (l * (A : ℤ)) a := mod_eq_centered _ _
  have hb : Int.ModEq (M : ℤ) (l * B) b := mod_eq_centered _ _
  have hScaled := hCong.mul_left l
  change Int.ModEq (M : ℤ) (l * ((A : ℤ) * product + B * (u : ℤ) + shift)) (l * (H : ℤ)) at hScaled
  have hExpanded : l * ((A : ℤ) * product + B * (u : ℤ) + shift) =
      (l * (A : ℤ)) * product + (l * B) * (u : ℤ) + l * shift := by
    rw [mul_add, mul_add, ← mul_assoc l (A : ℤ) product, ← mul_assoc l B (u : ℤ)]
  rw [hExpanded] at hScaled
  have hReduced := ((ha.mul_right product).add (hb.mul_right (u : ℤ))).add_right (l * shift)
  have hTarget : Int.ModEq (M : ℤ) (l * (H : ℤ)) (target : ℤ) := by
    dsimp only [l, target]
    rw [Int.natCast_mod, Nat.cast_mul]
    exact (Int.mod_modEq _ _).symm
  have hWitness : Int.ModEq (M : ℤ) witness (target : ℤ) :=
    hReduced.symm.trans (hScaled.trans hTarget)
  have htZ : (0 : ℤ) < t := by exact_mod_cast ht
  have huZ : (0 : ℤ) < u := by exact_mod_cast hu
  have hProductZ : product ≤ (productCap : ℤ) := by dsimp only [product]; exact_mod_cast hProduct
  have huHiZ : (u : ℤ) ≤ (row.last : ℤ) := by exact_mod_cast huHi
  have haBound := abs_mul_le_of_nonnegative (a := a) (mul_pos htZ huZ).le hProductZ
  have hbBound := abs_mul_le_of_nonnegative (a := b) huZ.le huHiZ
  have hsBound : |l * shift| ≤ l * (shiftCap : ℤ) := by
    rw [abs_mul, abs_of_nonneg hlZ.le]
    exact mul_le_mul_of_nonneg_left hShift hlZ.le
  have hBound : |witness| ≤ (bound : ℤ) := calc
    _ ≤ |a * product + b * (u : ℤ)| + |l * shift| := abs_add_le _ _
    _ ≤ (|a * product| + |b * (u : ℤ)|) + |l * shift| :=
      Int.add_le_add_right (abs_add_le (a * product) (b * (u : ℤ))) (|l * shift|)
    _ ≤ (|a| * (productCap : ℤ) + |b| * (row.last : ℤ)) + l * (shiftCap : ℤ) :=
      add_le_add (add_le_add haBound hbBound) hsBound
    _ = _ := by
      simp only [bound, l, Nat.cast_add, Nat.cast_mul, Int.natCast_natAbs]
      ac_rfl
  have hLowZ : (bound : ℤ) < (target : ℤ) := by exact_mod_cast hLow
  have hHighN : target + bound < M := Nat.add_lt_of_lt_sub' hHigh
  have hHighZ : (target : ℤ) + (bound : ℤ) < (M : ℤ) := by exact_mod_cast hHighN
  obtain ⟨hLower, hUpper⟩ := abs_le.mp hBound
  have hNeg : -witness ≤ (bound : ℤ) := by simpa only [neg_neg] using neg_le_neg hLower
  have hGap : (target : ℤ) - witness < (M : ℤ) := by
    rw [sub_eq_add_neg]
    exact (Int.add_le_add_left hNeg (target : ℤ)).trans_lt hHighZ
  exact not_mod_eq_of_gap (Int.sub_pos_of_lt (hUpper.trans_lt hLowZ)) hGap hWitness

/-- A checked row excludes both large eleven-weight sources for the terminal supplier. -/
theorem divided_terminal_row_excludes2974 {k j w W11 q t s : ℕ}
    {row : DividedTerminalWeightRow2974}
    (hRow : checkDividedTerminalRow2974 k j row = true) (hWeight : row.weight = w)
    (hq : 0 < q) (ht : 0 < t) (hqBound : q ≤ terminalOddPartCap2974 w)
    (hProduct : t * q ≤ terminalCorrectionProductCap2974 w)
    (hDvd : q ∣ terminalSeedQuotient2974 w + t)
    (hs : 0 < s) (hsBound : s ≤ smallElevenSeedProductCap2974 j) (hsOne : j = 0 → s = 1)
    (hSmall : 2 ^ (4930 - w) * 11 ^ W11 ≤ 2 ^ 14 * 10 ^ 503)
    (hBudget : ∀ Wcap rcap, W11 ≤ Wcap → padicValNat 11 q ≤ rcap →
      let a := largeElevenWeightFloor2974 k j Wcap rcap
      11 ^ a ∣ terminalSeedQuotient2974 w + t ∨
        Int.ModEq (11 ^ a) ((2 ^ w : ℤ) * ((t : ℤ) * (q : ℤ)) -
          (terminalSeedRemainder2974 w : ℤ) * (q : ℤ) + (s : ℤ) * (q : ℤ) - (t : ℤ))
          (terminalSeedQuotient2974 w : ℤ)) : False := by
  subst w
  simp only [checkDividedTerminalRow2974, Bool.and_eq_true, decide_eq_true_eq] at hRow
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
  obtain ⟨u, v, _, _, hu, huQ, htu, hvu, ht0, hDividedDvd, hDividedCong⟩ :=
    divide_terminal_congruences_at_2974 hq hPow hDvd hProduct hqBound
  simp only [checkDividedTerminalBand2974, Bool.and_eq_true, decide_eq_true_eq] at hBand
  obtain ⟨hExponent, hCheck⟩ := hBand
  cases hIntervals : band.intervals with
  | none =>
    have hNo : terminalCorrectionProductCap2974 row.weight / 11 ^ band.first <
        terminalCorrectionResidue2974 row.weight band.first := by simpa [hIntervals] using hCheck
    exact hNo.not_ge ht0
  | some intervals =>
    let D : ℕ := 11 ^ band.first
    let A : ℕ := 2 ^ row.weight
    let H := terminalDividedQuotient2974 row.weight band.first
    let M : ℕ := 11 ^ (largeElevenWeightFloor2974 k j row.smallElevenCap band.last - band.first)
    let Q := terminalOddPartCap2974 row.weight / D
    let V := terminalCorrectionProductCap2974 row.weight / D
    let C := terminalCorrectionProductCap2974 row.weight / D ^ 2
    let B := dividedTerminalCoefficient2974 j row.weight
    have hLattice : C < (M - H % M) % M ∧
        checkTerminalCover2974 DividedTerminalInterval2974.first DividedTerminalInterval2974.last
          (checkDividedTerminalInterval2974 j A B H M V C) (Q + 1) 1 intervals = true := by
      simpa only [hIntervals, Bool.and_eq_true, decide_eq_true_eq] using hCheck
    rcases hBudget row.smallElevenCap band.last hSmallCap hHi with hHigh | hHigh
    · have hv : v ≤ C := by
        simpa only [Nat.mul_one] using (Nat.mul_le_mul_left v (Nat.succ_le_of_lt hu)).trans hvu
      exact no_divided_zero_residue (Nat.pow_pos (by decide)) hLattice.1 hv
        (hDividedDvd hExponent hHigh)
    · obtain ⟨interval, hFirst, huLo, huHi, hInterval⟩ :=
        checked_cover_find hLattice.2 (Nat.succ_le_of_lt hu) (Nat.lt_succ_iff.mpr huQ)
      let shift : ℤ := if j = 0 then -(v : ℤ) else (s : ℤ) * u - v
      have hShift := interval_shift_bound hs hu hFirst huLo huHi hsBound hvu
      have hRewrite : (2 ^ row.weight : ℤ) * ((t : ℤ) * (u : ℤ)) -
          (terminalSeedRemainder2974 row.weight : ℤ) * (u : ℤ) +
          (s : ℤ) * (u : ℤ) - (v : ℤ) = (A : ℤ) * ((t : ℤ) * u) + B * u + shift := by
        by_cases hj : j = 0
        · rw [hsOne hj]
          simp only [A, B, shift, dividedTerminalCoefficient2974, if_pos hj, Nat.cast_pow, Nat.cast_ofNat]
          ring
        · simp only [A, B, shift, dividedTerminalCoefficient2974, if_neg hj, Nat.cast_pow, Nat.cast_ofNat]
          ring
      have hCong := hDividedCong hExponent hHigh
      rw [hRewrite] at hCong
      exact checked_interval_excludes hInterval ht hu huHi htu hShift
        (by simpa only [M, Nat.cast_pow, Nat.cast_ofNat] using hCong)

#print axioms divided_terminal_row_excludes2974

end OMA.Erdos1052Z11DividedLatticeKernel2974
