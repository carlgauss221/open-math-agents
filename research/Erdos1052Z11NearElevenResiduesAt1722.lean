import Erdos1052Z11NearSevenLargeElevenSuccessorCoverage

namespace OMA.Erdos1052Z11NearElevenResiduesAt1722

open OMA.Erdos1052Z11NearSevenLargeElevenSuccessorCoverage (survivorTree survivorIndices)

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 125000

private def residueClearance (t : ℕ) : Prop :=
  let r := ((11 : ℕ) ^ (2 * t) + 123) % 2 ^ 1722
  r + 244 * 10 ^ 512 < 2 ^ 1722 ∧ (t = 191 ∨ 244 * 10 ^ 512 < r)

private def decideResidueClearance (t : ℕ) : Decidable (residueClearance t) := by
  unfold residueClearance
  infer_instance

private def residueChecks (t : ℕ) : Bool := @decide _ (decideResidueClearance t)

private theorem residue_catalog_checked : survivorTree.toList.all residueChecks = true := by
  decide +kernel

private theorem residue_clearance_of_mem {t : ℕ} (ht : t ∈ survivorIndices) : residueClearance t := by
  have hList : t ∈ survivorTree.toList := List.mem_toFinset.mp ht
  exact @of_decide_eq_true _ (decideResidueClearance t)
    (List.all_eq_true.mp residue_catalog_checked t hList)

/-- The bounded positive correction is too small to carry across the next
multiple of `2^1722`. -/
theorem near_eleven_no_negative_cofactor_mod_1722 {t A : ℕ}
    (ht : t ∈ survivorIndices) (hA : 0 < A) (hBound : A ≤ 10 ^ 512) :
    ¬ (2 : ℕ) ^ 1722 ∣ 11 ^ (2 * t) + 123 + 244 * A := by
  intro hDvd
  let M : ℕ := 2 ^ 1722
  let Z : ℕ := 11 ^ (2 * t) + 123
  have hGap : Z % M + 244 * 10 ^ 512 < M := (residue_clearance_of_mem ht).1
  have hBelow : Z % M + 244 * A < M :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 244 hBound) (Z % M)).trans_lt hGap
  have hMod : Z % M + 244 * A ≡ 0 [MOD M] :=
    ((Nat.mod_modEq Z M).add_right (244 * A)).trans (Nat.modEq_zero_iff_dvd.mpr hDvd)
  have hZero := Nat.dvd_iff_mod_eq_zero.mp (Nat.modEq_zero_iff_dvd.mp hMod)
  rw [Nat.mod_eq_of_lt hBelow] at hZero
  exact (Nat.add_pos_right _ (Nat.mul_pos (by decide) hA)).ne' hZero

/-- For the remaining indices above 191 the residue also exceeds every
possible positive correction. -/
theorem near_eleven_no_positive_cofactor_mod_1722 {t A : ℕ}
    (ht : t ∈ survivorIndices) (ht191 : t ≠ 191) (hBound : A ≤ 10 ^ 512) :
    ¬ (11 : ℕ) ^ (2 * t) + 123 ≡ 244 * A [MOD 2 ^ 1722] := by
  intro hMod
  let M : ℕ := 2 ^ 1722
  let Z : ℕ := 11 ^ (2 * t) + 123
  obtain ⟨hHi, hLo⟩ := residue_clearance_of_mem ht
  have hCap : 244 * A ≤ 244 * (10 : ℕ) ^ 512 := Nat.mul_le_mul_left 244 hBound
  have hSmall : 244 * A < M :=
    hCap.trans_lt ((Nat.le_add_left _ _).trans_lt hHi)
  change Z % M = (244 * A) % M at hMod
  rw [Nat.mod_eq_of_lt hSmall] at hMod
  exact ((hLo.resolve_left ht191).not_ge (hMod ▸ hCap))

#print axioms near_eleven_no_negative_cofactor_mod_1722
#print axioms near_eleven_no_positive_cofactor_mod_1722

end OMA.Erdos1052Z11NearElevenResiduesAt1722
