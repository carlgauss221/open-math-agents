import Erdos1052Z11TenPrefixRanges

namespace OMA.Erdos1052Z11NearFourthThresholds

open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

def criticalGap (S : ℕ × ℕ) (k : ℕ) : ℕ :=
  2 * (k + 1) * S.2 - (k + 2) * S.1

def criticalLower (S : ℕ × ℕ) (k : ℕ) : ℕ :=
  (k + 2) * S.1 / criticalGap S k

private theorem threshold_mono_extend {S : ℕ × ℕ} {r l : ℕ}
    (hS : S.1 < 2 * S.2)
    (hR : (extendProducts S r).1 < 2 * (extendProducts S r).2)
    (hLower : l ≤ lowerThreshold S) : l ≤ lowerThreshold (extendProducts S r) := by
  have hOld := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hS)).mp hLower
  change l ≤ (S.1 * (r + 1)) / (2 * (S.2 * r) - S.1 * (r + 1))
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hR)).mpr
  have hDiff : 2 * (S.2 * r) - S.1 * (r + 1) ≤ (2 * S.2 - S.1) * r := by
    calc
      2 * (S.2 * r) - S.1 * (r + 1) ≤ 2 * (S.2 * r) - S.1 * r :=
        Nat.sub_le_sub_left (Nat.mul_le_mul_left S.1 (Nat.le_succ r)) _
      _ = (2 * S.2 - S.1) * r := by rw [Nat.sub_mul, Nat.mul_assoc]
  calc
    l * (2 * (S.2 * r) - S.1 * (r + 1)) ≤ l * ((2 * S.2 - S.1) * r) :=
      Nat.mul_le_mul_left l hDiff
    _ = (l * (2 * S.2 - S.1)) * r := by rw [Nat.mul_assoc]
    _ ≤ S.1 * r := Nat.mul_le_mul_right r hOld
    _ ≤ S.1 * (r + 1) := Nat.mul_le_mul_left S.1 (Nat.le_succ r)

private theorem threshold_of_scaled_lt {S : ℕ × ℕ} {k : ℕ}
    (hCap : (k + 2) * S.1 < (k + 1) * (2 * S.2)) :
    S.1 < 2 * S.2 ∧ lowerThreshold S ≤ k := by
  have hScaled : (k + 1) * S.1 < (k + 1) * (2 * S.2) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right S.1 (by omega)) hCap
  have hS := Nat.lt_of_mul_lt_mul_left hScaled
  refine ⟨hS, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hS)).mpr ?_)⟩
  have hSum : (k + 1) * (2 * S.2 - S.1) + (k + 1) * S.1 = (k + 1) * (2 * S.2) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hS.le]
  have hNumerator : (k + 2) * S.1 = (k + 1) * S.1 + S.1 := by ring
  change S.1 < (k + 1) * (2 * S.2 - S.1)
  omega

/-- A strict cutoff on the added prime controls the lower threshold of the enlarged product. -/
theorem threshold_bounds_of_critical {S : ℕ × ℕ} {r k l : ℕ}
    (hB : 0 < S.2) (hScale : (k + 2) * S.1 < 2 * (k + 1) * S.2)
    (hLower : l ≤ lowerThreshold S) (hR : 0 < r) (hCritical : criticalLower S k < r) :
    let R := extendProducts S r
    0 < R.2 ∧ R.1 < 2 * R.2 ∧ l ≤ lowerThreshold R ∧ lowerThreshold R ≤ k := by
  have hS : S.1 < 2 * S.2 :=
    (threshold_of_scaled_lt (S := S) (k := k) (by simpa only [mul_left_comm, mul_assoc] using hScale)).1
  have hCross : (k + 2) * S.1 < r * criticalGap S k :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hScale)).mp hCritical
  have hGap : (k + 2) * S.1 + criticalGap S k = 2 * (k + 1) * S.2 :=
    Nat.add_sub_of_le hScale.le
  have hScaled : (k + 2) * (extendProducts S r).1 < (k + 1) * (2 * (extendProducts S r).2) := by
    change (k + 2) * (S.1 * (r + 1)) < (k + 1) * (2 * (S.2 * r))
    calc
      (k + 2) * (S.1 * (r + 1)) = (k + 2) * S.1 * r + (k + 2) * S.1 := by ring
      _ < (k + 2) * S.1 * r + r * criticalGap S k := Nat.add_lt_add_left hCross _
      _ = ((k + 2) * S.1 + criticalGap S k) * r := by ring
      _ = (k + 1) * (2 * (S.2 * r)) := by rw [hGap]; ring
  obtain ⟨hRproper, hRupper⟩ := threshold_of_scaled_lt hScaled
  exact ⟨Nat.mul_pos hB hR, hRproper, threshold_mono_extend hS hRproper hLower, hRupper⟩

end OMA.Erdos1052Z11NearFourthThresholds
