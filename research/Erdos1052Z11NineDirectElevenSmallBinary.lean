import Erdos1052Z11NineDirectElevenBinaryResidues
import Erdos1052Z11NineDirectElevenLowLeafArithmetic

namespace OMA.Erdos1052Z11NineDirectElevenSmallBinary

open OMA.Erdos1052Z11NineDirectElevenBinaryResidues (eleven_direct_leaves_binary_residue_gt)
open OMA.Erdos1052Z11NineDirectElevenLowLeafArithmetic (two_direct_nonseeds_eleven_low_leaf_weights)

set_option Elab.async false
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 4000

private theorem modEq_pred_of_dvd_succ {M p : ℕ} (hM : 0 < M) (hp : M ∣ p + 1) :
    p ≡ M - 1 [MOD M] := by
  have hPred : M - 1 + 1 ≡ 0 [MOD M] := by
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hM)]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl M)
  exact Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr hp).trans hPred.symm)

private theorem binary_modulus_pred_square :
    ((2 : ℕ) ^ 1710 - 1) * (2 ^ 1710 - 1) ≡ 1 [MOD 2 ^ 1710] := by
  decide +kernel

/-- A lower residue gap forces one of the binary successor weights to be small. -/
theorem two_direct_eleven_small_binary {e r s a b j k A D F : ℕ}
    (hD : 0 < D) (hF : 0 < F) (hCap : A * D * F ≤ 10 ^ 508)
    (hRaw : 244 * A * r * s = 11 ^ e + 123)
    (hR : r + 1 = 2 ^ a * 11 ^ j * D) (hS : s + 1 = 2 ^ b * 11 ^ k * F)
    (hGap : 244 * 10 ^ 508 < ((11 : ℕ) ^ e + 123) % 2 ^ 1710) :
    a ≤ 1709 ∨ b ≤ 1709 := by
  by_cases ha : a ≤ 1709
  · exact Or.inl ha
  apply Or.inr
  by_contra hb
  let M : ℕ := 2 ^ 1710
  have hM : 0 < M := Nat.pow_pos (by decide : 0 < (2 : ℕ))
  have hrPow : (2 : ℕ) ^ a ∣ r + 1 := ⟨11 ^ j * D, by rw [hR, Nat.mul_assoc]⟩
  have hsPow : (2 : ℕ) ^ b ∣ s + 1 := ⟨11 ^ k * F, by rw [hS, Nat.mul_assoc]⟩
  have hrNeg : r ≡ M - 1 [MOD M] := modEq_pred_of_dvd_succ hM
    ((pow_dvd_pow 2 (show 1710 ≤ a by omega)).trans hrPow)
  have hsNeg : s ≡ M - 1 [MOD M] := modEq_pred_of_dvd_succ hM
    ((pow_dvd_pow 2 (show 1710 ≤ b by omega)).trans hsPow)
  have hSquare : (M - 1) * (M - 1) ≡ 1 [MOD M] := binary_modulus_pred_square
  have hProd : 244 * A * r * s ≡ 244 * A [MOD M] := by
    simpa only [Nat.mul_assoc, Nat.mul_one] using
      ((hrNeg.mul hsNeg).trans hSquare).mul_left (244 * A)
  rw [hRaw] at hProd
  have hACap : A ≤ 10 ^ 508 :=
    (Nat.le_mul_of_pos_right A hD).trans ((Nat.le_mul_of_pos_right (A * D) hF).trans hCap)
  have hResidue : ((11 : ℕ) ^ e + 123) % M ≤ 244 * 10 ^ 508 := calc
    _ = (244 * A) % M := hProd
    _ ≤ 244 * A := Nat.mod_le _ _
    _ ≤ _ := Nat.mul_le_mul_left 244 hACap
  exact hGap.not_ge hResidue

/-- Two direct eleven leaves have a small weight at each of 2 and 11.
Below the binary mass cut these two small weights occur at distinct leaves. -/
theorem two_direct_eleven_split_leaf_weights {e r s a b j k A D F : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * F ≤ 10 ^ 508)
    (heLo : 13094 ≤ e) (heHi : e ≤ 96366) (he4 : e % 4 = 2)
    (hRaw : 244 * A * r * s = 11 ^ e + 123)
    (hR : r + 1 = 2 ^ a * 11 ^ j * D) (hS : s + 1 = 2 ^ b * 11 ^ k * F) :
    (a ≤ 1709 ∨ b ≤ 1709) ∧ (j ≤ 490 ∨ k ≤ 490) ∧
      (a + b < 36808 →
        (a ≤ 1709 ∧ 490 < j ∧ 1709 < b ∧ k ≤ 490) ∨
        (b ≤ 1709 ∧ 490 < k ∧ 1709 < a ∧ j ≤ 490)) := by
  obtain ⟨hEleven, hRight, hLeft⟩ :=
    two_direct_nonseeds_eleven_low_leaf_weights hr hs hA hD hF hCap heLo hRaw hR hS
  have hBinary := two_direct_eleven_small_binary hD hF hCap hRaw hR hS
    (eleven_direct_leaves_binary_residue_gt heLo heHi he4)
  refine ⟨hBinary, hEleven, ?_⟩
  intro hSum
  have hNoLeft (ha : a ≤ 1709) (hj : j ≤ 490) : False := (hLeft ha hj).not_gt hSum
  have hNoRight (hb : b ≤ 1709) (hk : k ≤ 490) : False := (hRight hb hk).not_gt hSum
  rcases hBinary with ha | hb
  · have hj : 490 < j := lt_of_not_ge (hNoLeft ha)
    have hk : k ≤ 490 := hEleven.resolve_left (not_le_of_gt hj)
    have hb : 1709 < b := lt_of_not_ge (fun h => hNoRight h hk)
    exact Or.inl ⟨ha, hj, hb, hk⟩
  · have hk : 490 < k := lt_of_not_ge (hNoRight hb)
    have hj : j ≤ 490 := hEleven.resolve_right (not_le_of_gt hk)
    have ha : 1709 < a := lt_of_not_ge (fun h => hNoLeft h hj)
    exact Or.inr ⟨hb, hk, ha, hj⟩

#print axioms two_direct_eleven_small_binary
#print axioms two_direct_eleven_split_leaf_weights

end OMA.Erdos1052Z11NineDirectElevenSmallBinary
