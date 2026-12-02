import Erdos1052Z11ProductTerminalChecks
import Erdos1052Z11ExactTerminalCofactorProduct
import Erdos1052Z11TerminalProductGap
import Erdos1052Z11DividedLatticeKernel2974
import Batteries.Tactic.OpenPrivate

/-! Soundness of the exact terminal product checks. -/

namespace OMA.Erdos1052Z11ProductTerminalKernel

open OMA.Erdos1052Z11DividedLatticeDataEarly
open OMA.Erdos1052Z11ProductTerminalChecks
open OMA.Erdos1052Z11DivideTerminalCongruencesEarly (divide_terminal_congruences_early)
open OMA.Erdos1052Z11ExactTerminalCofactorProduct (divided_terminal_cofactor_product)
open OMA.Erdos1052Z11HighElevenSeedSuccessorEarly (earlyLargeElevenWeightFloor)
open OMA.Erdos1052Z11TerminalProductGap (terminal_product_gap_excludes)
open private checked_cover_find from Erdos1052Z11DividedLatticeKernel2974

/-- A checked product row rules out both sources of the large eleven valuation. -/
theorem product_terminal_row_excludes {e k j w W11 q t z s klink : ℕ}
    {row : ProductTerminalWeightRow}
    (hRow : checkProductTerminalRow e k j row = true) (hWeight : row.weight = w)
    (hq : 0 < q) (ht : 0 < t) (hqBound : q ≤ earlyTerminalOddPartCap e w)
    (hProduct : t * q ≤ earlyTerminalCorrectionProductCap e w)
    (hExact : earlyTerminalSeedQuotient e w + t = q * (z * s) * klink)
    (hSmall : 2 ^ (4930 - w) * 11 ^ W11 ≤ 2 ^ 14 * 10 ^ 503)
    (hSource : ∀ Wcap rcap, W11 ≤ Wcap → padicValNat 11 q ≤ rcap →
      let a := earlyLargeElevenWeightFloor e k j Wcap rcap
      11 ^ a ∣ klink ∨ 11 ^ a ∣ z + 1) : False := by
  subst w
  simp only [checkProductTerminalRow, Bool.and_eq_true, decide_eq_true_eq] at hRow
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
  have hPower : 11 ^ band.first ∣ q :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : (11 : ℕ) ≠ 1) hq.ne').mpr hLo
  let D : ℕ := 11 ^ band.first
  let V := earlyTerminalCorrectionProductCap e row.weight
  let H := earlyTerminalDividedQuotient e row.weight band.first
  let C := V / D ^ 2
  let M : ℕ := 11 ^ earlyLargeElevenWeightFloor e k j row.smallElevenCap band.last
  have hChecked : V / D < earlyTerminalCorrectionResidue e row.weight band.first ∨
      (2 ≤ M ∧ (H + C < M - 1 ∨ C + (H + C) / (M - 1) < (M - H % M) % M)) :=
    of_decide_eq_true hBand
  rcases hChecked with hResidue | ⟨hM, hCheck⟩
  · have hDvd : q ∣ earlyTerminalSeedQuotient e row.weight + t :=
      ⟨(z * s) * klink, by rw [hExact, Nat.mul_assoc]⟩
    obtain ⟨_, _, _, _, _, _, _, _, ht0, _, _⟩ :=
      divide_terminal_congruences_early hq hPower hDvd hProduct hqBound
    exact hResidue.not_ge ht0
  · obtain ⟨u, v, hu, hv, hEq⟩ :=
      divided_terminal_cofactor_product hq hPower hExact hProduct hqBound
    have hRawPos : 0 < earlyTerminalSeedQuotient e row.weight + t := ht.trans_le (Nat.le_add_left _ _)
    have hRawNe : q * (z * s) * klink ≠ 0 := (hExact ▸ hRawPos).ne'
    have hCofactorPos : 0 < z * s := Nat.pos_of_ne_zero fun hZero =>
      hRawNe (by rw [hZero, Nat.mul_zero, Nat.zero_mul])
    have hLinkPos : 0 < klink := Nat.pos_of_ne_zero fun hZero =>
      hRawNe (by rw [hZero, Nat.mul_zero])
    have hPositive : 0 < H + v := hEq.symm ▸ Nat.mul_pos (Nat.mul_pos hu hCofactorPos) hLinkPos
    have hIdentity : H + v = u * z * s * klink := by simpa only [Nat.mul_assoc] using hEq
    exact terminal_product_gap_excludes hM hPositive hIdentity hv
      (hSource row.smallElevenCap band.last hSmallCap hHi) hCheck

#print axioms product_terminal_row_excludes

end OMA.Erdos1052Z11ProductTerminalKernel
