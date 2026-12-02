import Erdos1052Z11NestedSophieDivisibility
import Erdos1052Z11NineSophieCompanionBinaryResidue
import Erdos1052Z11ElevenSeedPositiveCorrection

namespace OMA.Erdos1052Z11NineTerminalBinaryHighArithmetic

open OMA.Erdos1052Z11NestedSophieDivisibility
open OMA.Erdos1052Z11NineSophieCompanionBinaryResidue
open OMA.Erdos1052Z11ElevenSeedPositiveCorrection

set_option exponentiation.threshold 5300

/-- The two successor factorizations give a positive correction to the raw
Sophie block. Its binary residue bounds the binary power in that correction,
and the size of the block then forces the eleven power past the given gap. -/
theorem terminal_binary_sophie_high_impossible {u c x s A F j k v : ℕ}
    (hu : 60001 ≤ u) (sign : Bool) (hc : c = 1 ∨ c = 5)
    (hRaw : (if sign then sophiePlus u else sophieMinus u) = c * x)
    (hx : x + 1 = 2 * 11 ^ j * A * s) (hs : s + 1 = 2 ^ v * 11 ^ k * F)
    (hj : j ≤ 3) (hA : 0 < A) (hF : 0 < F) (hAF : A * F ≤ 10 ^ 508)
    (hGap : (if sign then sophiePlus u else sophieMinus u) % 11 ^ 512 +
      5 * (2 * 11 ^ 3 * 10 ^ 508 + 1) < 11 ^ 512) : False := by
  let R := if sign then sophiePlus u else sophieMinus u
  let D := 2 * 11 ^ j * A
  let C := c * (D + 1)
  change R = c * x at hRaw
  change x + 1 = D * s at hx
  have hFloorResidue : 2 ^ (u - 1) ≤ R ∧ R % 2 ^ 3440 = 1 := by
    simpa only [R, sophiePlus, sophieMinus] using
      nine_sophie_companion_binary_residue (hu.trans' (by decide)) sign
  obtain ⟨hFloor, hResidue⟩ := hFloorResidue
  obtain ⟨hcPos, hcMax⟩ : 0 < c ∧ c ≤ 5 := by rcases hc with rfl | rfl <;> decide
  have hDPos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos Nat.zero_lt_two (Nat.pow_pos (by decide))) hA
  have hCPos : 0 < C := Nat.mul_pos hcPos (hDPos.trans_le (Nat.le_add_right D 1))
  have hAMax : A ≤ 10 ^ 508 := (Nat.le_mul_of_pos_right A hF).trans hAF
  have hDMax : D ≤ 2 * 11 ^ 3 * 10 ^ 508 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hj)) hAMax
  have hCMax : C ≤ 5 * (2 * 11 ^ 3 * 10 ^ 508 + 1) :=
    Nat.mul_le_mul hcMax (Nat.add_le_add_right hDMax 1)
  have hIdentity : R + C = 2 ^ (v + 1) * (c * (11 ^ (j + k) * (A * F))) := calc
    _ = c * ((x + 1) + D) := by rw [hRaw]; dsimp only [C]; ring
    _ = c * (D * (s + 1)) := by rw [hx]; ring
    _ = _ := by rw [hs, pow_succ (2 : ℕ) v, pow_add (11 : ℕ) j k]; dsimp only [D]; ring
  have hModDvd : (2 : ℕ) ^ 1710 ∣ 2 ^ 3440 := Nat.pow_dvd_pow 2 (by decide)
  have hBinary : R % 2 ^ 1710 = 1 := by
    rw [← Nat.mod_mod_of_dvd R hModDvd, hResidue]
    exact Nat.mod_eq_of_lt (Nat.one_lt_pow (by decide) (by decide))
  have hBinaryGap : R % 2 ^ 1710 + 5 * (2 * 11 ^ 3 * 10 ^ 508 + 1) < 2 ^ 1710 := by
    rw [hBinary]
    decide +kernel
  have hv : v + 1 < 1710 := by
    by_contra! hLarge
    have hDiv : (2 : ℕ) ^ 1710 ∣ R + C := by
      rw [hIdentity]
      exact (Nat.pow_dvd_pow 2 hLarge).trans (dvd_mul_right _ _)
    exact positive_correction_not_dvd hCPos hCMax hBinaryGap hDiv
  have hk : 512 ≤ k := by
    by_contra! hSmall
    have hWeightBound : (2 : ℕ) ^ (v + 1) ≤ 2 ^ 1709 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hElevenBound : (11 : ℕ) ^ (j + k) ≤ 11 ^ 514 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hUpper : R < (2 : ℕ) ^ 5200 := calc
      _ ≤ R + C := Nat.le_add_right _ _
      _ = _ := hIdentity
      _ ≤ 2 ^ 1709 * (5 * (11 ^ 514 * 10 ^ 508)) :=
        Nat.mul_le_mul hWeightBound (Nat.mul_le_mul hcMax (Nat.mul_le_mul hElevenBound hAF))
      _ < _ := by decide +kernel
    have hLower : (2 : ℕ) ^ 5200 ≤ 2 ^ (u - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact hUpper.not_ge (hLower.trans hFloor)
  have hDiv : (11 : ℕ) ^ 512 ∣ R + C := by
    rw [hIdentity]
    have hFactor : (11 : ℕ) ^ 512 ∣ 11 ^ (j + k) := Nat.pow_dvd_pow 11 (by omega)
    exact ((hFactor.trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)).trans (dvd_mul_left _ _)
  exact positive_correction_not_dvd hCPos hCMax hGap hDiv

#print axioms terminal_binary_sophie_high_impossible

end OMA.Erdos1052Z11NineTerminalBinaryHighArithmetic
