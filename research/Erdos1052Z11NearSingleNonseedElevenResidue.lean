import Erdos1052Z11NearSevenLargeElevenSuccessorCoverage

namespace OMA.Erdos1052Z11NearSingleNonseedElevenResidue

open OMA.Erdos1052Z11NearSevenLargeElevenSuccessorCoverage (survivorTree survivorIndices)

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 125000

private def clearanceCheck (t : ℕ) : Bool :=
  decide (((11 : ℕ) ^ (2 * t) + 123) % 2 ^ 3896 + 244 * 10 ^ 663 < 2 ^ 3896)

private theorem catalog_clearance_checked : survivorTree.toList.all clearanceCheck = true := by
  decide +kernel

/-- No retained half-index allows the bounded cofactor to complete a multiple of `2^3896`. -/
theorem near_eleven_residue_excludes_small_positive_cofactor {t A : ℕ}
    (ht : t ∈ survivorIndices) (hA : 0 < A) (hBound : A ≤ 10 ^ 663) :
    ¬ (2 : ℕ) ^ 3896 ∣ 11 ^ (2 * t) + 123 + 244 * A := by
  intro hDvd
  let M : ℕ := 2 ^ 3896
  let Z : ℕ := 11 ^ (2 * t) + 123
  have hList : t ∈ survivorTree.toList := List.mem_toFinset.mp ht
  have hGap : Z % M + 244 * 10 ^ 663 < M :=
    of_decide_eq_true (List.all_eq_true.mp catalog_clearance_checked t hList)
  have hBelow : Z % M + 244 * A < M :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 244 hBound) (Z % M)).trans_lt hGap
  have hMod : Z % M + 244 * A ≡ 0 [MOD M] :=
    ((Nat.mod_modEq Z M).add_right (244 * A)).trans (Nat.modEq_zero_iff_dvd.mpr hDvd)
  have hZero := Nat.dvd_iff_mod_eq_zero.mp (Nat.modEq_zero_iff_dvd.mp hMod)
  rw [Nat.mod_eq_of_lt hBelow] at hZero
  exact (Nat.add_pos_right _ (Nat.mul_pos (by decide) hA)).ne' hZero

#print axioms near_eleven_residue_excludes_small_positive_cofactor

end OMA.Erdos1052Z11NearSingleNonseedElevenResidue
