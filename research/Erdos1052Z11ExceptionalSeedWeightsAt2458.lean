import Erdos1052Z11OddPartBoundsAt2458And2558
import Erdos1052Z11ElevenTerminalOddPart

namespace OMA.Erdos1052Z11ExceptionalSeedWeightsAt2458

open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2458)
open OMA.Erdos1052Z11ElevenTerminalOddPart (complement_mod_eq_of_dvd_add)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 9000

private def exceptionalExterior : ℕ := 2 ^ 4198 * 1331 - 1
private def elevenModulus : ℕ := 11 ^ 117
private def complementRemainder : ℕ := exceptionalExterior - elevenSeed2458 % exceptionalExterior
private def quotientBound : ℕ := 456699553322336283660018
private def residueMultiplier : ℕ := 789229538142584538626273
private def scaledRemainder : ℕ := residueMultiplier * complementRemainder % elevenModulus
private def scaledStep : ℕ := residueMultiplier * exceptionalExterior % elevenModulus

private theorem complement_checks :
    0 < exceptionalExterior ∧ 0 < elevenSeed2458 % exceptionalExterior ∧
      elevenSeed2458 / (2 * exceptionalExterior - 1) <
        complementRemainder + exceptionalExterior * (quotientBound + 1) ∧
      Nat.Coprime elevenModulus exceptionalExterior ∧
      elevenSeed2458 < (elevenModulus * exceptionalExterior - 1) * complementRemainder := by
  decide +kernel

private theorem scaled_residue_checks :
    0 < scaledRemainder ∧
      scaledRemainder + scaledStep * quotientBound + residueMultiplier * 10 ^ 90 < elevenModulus := by
  decide +kernel

/-- The exceptional exterior contributes exactly three to the eleven
valuation. The other linked successor and the second large seed divisor
each contribute at most 116. -/
theorem exceptional_seed_weights_at_2458 {r y d z s : ℕ}
    (hr : r + 1 = 2 ^ 4198 * 1331) (hOrder : r < y) (hLink : r ∣ y + 1)
    (hProd : elevenSeed2458 = y * d) (hd : z * s = d) (hs : s ≤ 10 ^ 90) :
    padicValNat 11 (r + 1) = 3 ∧ padicValNat 11 (y + 1) ≤ 116 ∧
      padicValNat 11 (z + 1) ≤ 116 := by
  have hrEq : r = exceptionalExterior := by
    unfold exceptionalExterior
    rw [← hr, Nat.add_sub_cancel]
  subst r
  obtain ⟨hrPos, hSeedRem, hQBound, hCoprime, hProductBound⟩ := complement_checks
  have hdLink : exceptionalExterior ∣ elevenSeed2458 + d := by
    simpa only [hProd, Nat.add_mul, one_mul] using Nat.dvd_mul_right_of_dvd hLink d
  have hdRem : d % exceptionalExterior = complementRemainder :=
    complement_mod_eq_of_dvd_add hrPos hSeedRem hdLink
  let k := d / exceptionalExterior
  have hdEq : d = complementRemainder + exceptionalExterior * k := by
    have hSplit := Nat.mod_add_div d exceptionalExterior
    rw [hdRem] at hSplit
    exact hSplit.symm
  have hyLower : 2 * exceptionalExterior - 1 ≤ y := by
    obtain ⟨u, hu⟩ := hLink
    have huTwo : 2 ≤ u := by
      by_contra! huSmall
      have huBound : exceptionalExterior * u ≤ exceptionalExterior := by
        simpa only [Nat.mul_one] using
          Nat.mul_le_mul_left exceptionalExterior (show u ≤ 1 by omega)
      omega
    exact Nat.sub_le_iff_le_add.mpr (by
      rw [hu, Nat.mul_comm 2 exceptionalExterior]
      exact Nat.mul_le_mul_left exceptionalExterior huTwo)
  have hdUpper : d ≤ elevenSeed2458 / (2 * exceptionalExterior - 1) := by
    apply (Nat.le_div_iff_mul_le (by decide +kernel : 0 < 2 * exceptionalExterior - 1)).mpr
    rw [hProd, Nat.mul_comm d]
    exact Nat.mul_le_mul_right d hyLower
  have hk : k ≤ quotientBound := by
    by_contra! hkLarge
    have hLower : complementRemainder + exceptionalExterior * (quotientBound + 1) ≤ d := by
      rw [hdEq]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left exceptionalExterior hkLarge) _
    exact hQBound.not_ge (hLower.trans hdUpper)
  refine ⟨?_, ?_, ?_⟩
  · rw [hr]
    change padicValNat 11 (2 ^ 4198 * 11 ^ 3) = 3
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact padicValNat_mul_pow_right (p := 2) (q := 11) 4198 3 (by decide)
  · by_contra! hyLarge
    have hyPow : elevenModulus ∣ y + 1 :=
      (pow_dvd_pow 11 (show 117 ≤ padicValNat 11 (y + 1) from hyLarge)).trans pow_padicValNat_dvd
    have hyDvd := hCoprime.mul_dvd_of_dvd_of_dvd hyPow hLink
    have hyBig : elevenModulus * exceptionalExterior - 1 ≤ y :=
      Nat.sub_le_iff_le_add.mpr (Nat.le_of_dvd (Nat.succ_pos y) hyDvd)
    have hdBig : complementRemainder ≤ d := by
      rw [hdEq]
      exact Nat.le_add_right _ _
    exact hProductBound.not_ge (hProd.symm ▸ Nat.mul_le_mul hyBig hdBig)
  · by_contra! hzLarge
    have hzPow : elevenModulus ∣ z + 1 :=
      (pow_dvd_pow 11 (show 117 ≤ padicValNat 11 (z + 1) from hzLarge)).trans pow_padicValNat_dvd
    have hdDvd : elevenModulus ∣ d + s := by
      simpa only [Nat.add_mul, one_mul, hd] using Nat.dvd_mul_right_of_dvd hzPow s
    have hScaled : elevenModulus ∣ residueMultiplier * (d + s) :=
      Nat.dvd_mul_left_of_dvd hdDvd residueMultiplier
    have hMod : residueMultiplier * (d + s) ≡
        scaledRemainder + scaledStep * k + residueMultiplier * s [MOD elevenModulus] := by
      rw [hdEq, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
      exact ((Nat.mod_modEq (residueMultiplier * complementRemainder) elevenModulus).symm.add
        ((Nat.mod_modEq (residueMultiplier * exceptionalExterior) elevenModulus).symm.mul_right k)
        ).add_right (residueMultiplier * s)
    have hDvd := (hMod.dvd_iff (dvd_refl elevenModulus)).mp hScaled
    obtain ⟨hResiduePos, hResidueBound⟩ := scaled_residue_checks
    have hPos : 0 < scaledRemainder + scaledStep * k + residueMultiplier * s :=
      hResiduePos.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have hBound := Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left scaledStep hk) scaledRemainder)
      (Nat.mul_le_mul_left residueMultiplier hs)
    exact (hBound.trans_lt hResidueBound).not_ge (Nat.le_of_dvd hPos hDvd)

#print axioms exceptional_seed_weights_at_2458

end OMA.Erdos1052Z11ExceptionalSeedWeightsAt2458
