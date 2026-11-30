import Erdos1052Z11TenPrefixRanges

namespace OMA.Erdos1052Z11NinthCutFromEleventh

open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)

/-- If the next value equals the successor of the new threshold, the inserted
value lies in a short interval and its weight squared raises the old ratio to two. -/
theorem ninth_cut_of_forced_eleventh {R : ℕ × ℕ} {z x : ℕ}
    (hBelow : R.1 < 2 * R.2) (hz : lowerThreshold R < z)
    (hx : x = lowerThreshold (extendProducts R z) + 1) (hzx : z < x) :
    z < 2 * lowerThreshold R + 3 ∧ 2 * R.2 * z ^ 2 ≤ R.1 * (z + 1) ^ 2 := by
  let T := lowerThreshold R
  let D := 2 * R.2 - R.1
  let Q := extendProducts R z
  let E := 2 * Q.2 - Q.1
  have hD : 0 < D := Nat.sub_pos_of_lt hBelow
  have hDSum : D + R.1 = 2 * R.2 := Nat.sub_add_cancel hBelow.le
  have hAbove : R.1 < z * D := (Nat.div_lt_iff_lt_mul hD).mp hz
  have hQBelow : Q.1 < 2 * Q.2 := by
    change R.1 * (z + 1) < 2 * (R.2 * z)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc 2 R.2 z, ← hDSum, Nat.add_mul]
    rw [Nat.mul_comm D z, Nat.add_comm (z * D) (R.1 * z)]
    exact Nat.add_lt_add_left hAbove _
  have hE : 0 < E := Nat.sub_pos_of_lt hQBelow
  have hESum : E + Q.1 = 2 * Q.2 := Nat.sub_add_cancel hQBelow.le
  have hzNext : z ≤ lowerThreshold Q := by
    change z ≤ lowerThreshold (extendProducts R z)
    omega
  have hzProd : z * E ≤ Q.1 := (Nat.le_div_iff_mul_le hE).mp hzNext
  have hSquare : 2 * R.2 * z ^ 2 ≤ R.1 * (z + 1) ^ 2 := calc
    _ = z * (2 * Q.2) := by simp only [Q, extendProducts]; ring
    _ = z * E + z * Q.1 := by rw [← hESum, Nat.mul_add]
    _ ≤ Q.1 + z * Q.1 := Nat.add_le_add_right hzProd _
    _ = R.1 * (z + 1) ^ 2 := by simp only [Q, extendProducts]; ring
  refine ⟨?_, hSquare⟩
  change z < 2 * T + 3
  by_contra! hTooLarge
  have hFloor : R.1 < (T + 1) * D :=
    (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self T)
  have hProduct : D * z ^ 2 ≤ R.1 * (2 * z + 1) := by
    have hExpanded : D * z ^ 2 + R.1 * z ^ 2 ≤ R.1 * (2 * z + 1) + R.1 * z ^ 2 := calc
      _ = 2 * R.2 * z ^ 2 := by rw [← Nat.add_mul, hDSum]
      _ ≤ R.1 * (z + 1) ^ 2 := hSquare
      _ = _ := by ring
    exact Nat.le_of_add_le_add_right hExpanded
  have hSmall : T + 1 < z := by omega
  have hPoly : (T + 1) * (2 * z + 1) ≤ z ^ 2 := calc
    _ ≤ (2 * T + 3) * z := by nlinarith only [hSmall]
    _ ≤ _ := by simpa only [pow_two] using Nat.mul_le_mul_right z hTooLarge
  have hImpossible : D * z ^ 2 < D * z ^ 2 := calc
    _ ≤ R.1 * (2 * z + 1) := hProduct
    _ < ((T + 1) * D) * (2 * z + 1) := Nat.mul_lt_mul_of_pos_right hFloor (by omega)
    _ = D * ((T + 1) * (2 * z + 1)) := by ring
    _ ≤ D * z ^ 2 := Nat.mul_le_mul_left D hPoly
  exact (Nat.lt_irrefl _) hImpossible

end OMA.Erdos1052Z11NinthCutFromEleventh
