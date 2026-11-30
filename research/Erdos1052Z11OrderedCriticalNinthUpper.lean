import Erdos1052Z11TenPrefixRanges

namespace OMA.Erdos1052Z11OrderedCriticalNinthUpper

open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)

/-- An eighth prime below the critical ninth value is bounded by the seventh prefix threshold. -/
theorem ordered_critical_ninth_upper {R : ℕ × ℕ} {w : ℕ}
    (hGap : (extendProducts R w).1 < 2 * (extendProducts R w).2)
    (hw : w < lowerThreshold (extendProducts R w) + 1) :
    w ≤ 2 * lowerThreshold R + 2 := by
  let d := 2 * R.2 - R.1
  let d8 := 2 * (extendProducts R w).2 - (extendProducts R w).1
  let T := lowerThreshold R
  have hwExpand : R.1 * (w + 1) = R.1 * w + R.1 := Nat.mul_succ _ _
  have hExtend : R.1 * (w + 1) < (2 * R.2) * w := by
    simpa only [extendProducts, Prod.fst, Prod.snd, Nat.mul_assoc] using hGap
  have hRaw : R.1 < 2 * R.2 := Nat.lt_of_mul_lt_mul_right
    ((Nat.mul_le_mul_left R.1 (Nat.le_succ w)).trans_lt hExtend)
  have hd : 0 < d := Nat.sub_pos_of_lt hRaw
  have hd8 : 0 < d8 := Nat.sub_pos_of_lt hGap
  have hShift : d * w = d8 + R.1 := by
    have hExpand := hExtend
    rw [hwExpand] at hExpand
    dsimp only [d, d8, extendProducts, Prod.fst, Prod.snd]
    rw [Nat.sub_mul, ← Nat.mul_assoc, hwExpand]
    omega
  have hMin : w * d8 ≤ R.1 * (w + 1) :=
    (Nat.le_div_iff_mul_le hd8).mp (Nat.lt_succ_iff.mp hw)
  have hSquare : w ^ 2 * d ≤ R.1 * (2 * w + 1) := calc
    _ = w * (d * w) := by rw [pow_two]; ac_rfl
    _ = w * d8 + w * R.1 := by rw [hShift, Nat.mul_add]
    _ ≤ R.1 * (w + 1) + w * R.1 := Nat.add_le_add_right hMin _
    _ = _ := by ring
  have hFloor : R.1 < (T + 1) * d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self T)
  have hBound : w ^ 2 < (T + 1) * (2 * w + 1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    calc
      _ ≤ R.1 * (2 * w + 1) := hSquare
      _ < (T + 1) * d * (2 * w + 1) :=
        Nat.mul_lt_mul_of_pos_right hFloor (Nat.succ_pos _)
      _ = _ := by ac_rfl
  change w ≤ 2 * T + 2
  by_contra! hwBig
  have hwLower : 2 * (T + 1) + 1 ≤ w := by omega
  have hImpossible : (T + 1) * (2 * w + 1) < w ^ 2 := calc
    _ = 2 * (T + 1) * w + (T + 1) := by ring
    _ < 2 * (T + 1) * w + w := Nat.add_lt_add_left (by omega) _
    _ = w * (2 * (T + 1) + 1) := by ring
    _ ≤ w * w := Nat.mul_le_mul_left w hwLower
    _ = _ := (pow_two _).symm
  exact hBound.not_ge hImpossible.le

end OMA.Erdos1052Z11OrderedCriticalNinthUpper
