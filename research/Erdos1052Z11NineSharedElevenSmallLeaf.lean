import Erdos1052Z11NineTwoElevenChainGaps
import Erdos1052Z11NineElevenChainValuationCuts
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NineSharedElevenSmallLeaf

open OMA.Erdos1052Z11NineTwoElevenChainGaps (nine_two_eleven_chain_gap_2483)
open OMA.Erdos1052Z11NineElevenChainValuationCuts (not_dvd_add_of_positive_correction_in_gap)

set_option Elab.async false
set_option exponentiation.threshold 3500

/-- The shared eleven parent cannot have a child with successor at most `2^226`. -/
theorem nine_shared_eleven_small_leaf_impossible
    {e y z r t A D F H j k ell h alpha beta : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F) (hH : 0 < H)
    (hCap : A * D * F * H ≤ 2 ^ 203) (heHi : e ≤ 379078) (he4 : e % 4 = 2)
    (hJK : j + k ≤ 565) (hK : k ≤ 563) (hWLo : 2743 ≤ alpha + beta)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r * t) (hz : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ alpha * 11 ^ ell * F) (hT : t + 1 = 2 ^ beta * 11 ^ h * H)
    (hSmall : t + 1 ≤ 2 ^ 226) : False := by
  have hBeta : beta ≤ 226 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    calc
      (2 : ℕ) ^ beta ≤ 2 ^ beta * 11 ^ h * H :=
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < (11 : ℕ)))).trans
          (Nat.le_mul_of_pos_right _ hH)
      _ = t + 1 := hT.symm
      _ ≤ _ := hSmall
  have hAlpha : 2483 ≤ alpha := by omega
  have hRDiv : (2 : ℕ) ^ 2483 ∣ r + 1 := by
    rw [hR]
    exact ((pow_dvd_pow 2 hAlpha).mul_right _).mul_right _
  let correction : ℕ := 1 + 122 * z * (2 * 11 ^ j * A * t + 1)
  have hIdentity : (11 : ℕ) ^ e + correction = 244 * 11 ^ j * A * z * t * (r + 1) := calc
    _ = (1 + 11 ^ e) + 122 * z * (2 * 11 ^ j * A * t + 1) := by
      dsimp only [correction]
      ac_rfl
    _ = 122 * z * (y + 1) + 244 * 11 ^ j * A * z * t := by rw [← hRaw]; ring
    _ = _ := by rw [hy]; ring
  have hDiv : (2 : ℕ) ^ 2483 ∣ 11 ^ e + correction := by
    rw [hIdentity]
    exact hRDiv.mul_left _
  have hProductPos : 0 < A * D * F * H := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA hD) hF) hH
  have hAD : A * D ≤ (2 : ℕ) ^ 203 :=
    (Nat.le_of_dvd hProductPos ⟨F * H, by ac_rfl⟩).trans hCap
  have hDCap : D ≤ (2 : ℕ) ^ 203 := (Nat.le_mul_of_pos_left D hA).trans hAD
  have hZ : z ≤ 2 * 11 ^ k * D := (Nat.le_succ z).trans_eq hz
  have hTCut : t ≤ (2 : ℕ) ^ 226 := (Nat.le_succ t).trans hSmall
  have hMainTerm : 244 * 11 ^ j * A * z * t ≤ 488 * 2 ^ 429 * 11 ^ 565 := calc
    _ ≤ 244 * 11 ^ j * A * (2 * 11 ^ k * D) * 2 ^ 226 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hZ) hTCut
    _ = 488 * (A * D * 2 ^ 226) * 11 ^ (j + k) := by rw [pow_add]; ring
    _ ≤ 488 * (2 ^ 203 * 2 ^ 226) * 11 ^ 565 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hAD))
        (Nat.pow_le_pow_right (by decide) hJK)
    _ = _ := by rw [← pow_add]
  have hIdleTerm : 122 * z ≤ 244 * 2 ^ 203 * 11 ^ 563 := calc
    _ ≤ 122 * (2 * 11 ^ k * D) := Nat.mul_le_mul_left _ hZ
    _ = (244 * D) * 11 ^ k := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hDCap) (Nat.pow_le_pow_right (by decide) hK)
  have hCorrection : correction < 11 ^ 704 := calc
    _ = 244 * 11 ^ j * A * z * t + 122 * z + 1 := by dsimp only [correction]; ring
    _ ≤ 488 * 2 ^ 429 * 11 ^ 565 + 244 * 2 ^ 203 * 11 ^ 563 + 1 :=
      Nat.add_le_add_right (Nat.add_le_add hMainTerm hIdleTerm) _
    _ < _ := by decide +kernel
  exact not_dvd_add_of_positive_correction_in_gap (by dsimp only [correction]; omega)
    hCorrection (nine_two_eleven_chain_gap_2483 heHi he4) hDiv

#print axioms nine_shared_eleven_small_leaf_impossible

end OMA.Erdos1052Z11NineSharedElevenSmallLeaf
