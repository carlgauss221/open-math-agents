import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11ElevenSuccessorBinaryGapThrough1954

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 5200

private def exponentList : List ℕ := [1574, 1646, 1658, 1906, 1954]

private def binaryGap (e w : ℕ) : ℕ :=
  2 ^ w - (((1 + 11 ^ e) / 122) % 2 ^ w)

private def gapColumn (w : ℕ) : Bool :=
  exponentList.all fun e => decide ((2 : ℕ) ^ w ≤ 2 ^ 16 * binaryGap e w)

private theorem gap_column_at {a count w : ℕ}
    (h : (List.range' a count).all gapColumn = true) (ha : a ≤ w) (hw : w < a + count) :
    gapColumn w = true := List.all_eq_true.mp h w (List.mem_range'_1.mpr ⟨ha, hw⟩)

private theorem checked_00 : (List.range' 0 256).all gapColumn = true := by
  decide +kernel

private theorem checked_01 : (List.range' 256 256).all gapColumn = true := by
  decide +kernel

private theorem checked_02 : (List.range' 512 256).all gapColumn = true := by
  decide +kernel

private theorem checked_03 : (List.range' 768 256).all gapColumn = true := by
  decide +kernel

private theorem checked_04 : (List.range' 1024 256).all gapColumn = true := by
  decide +kernel

private theorem checked_05 : (List.range' 1280 256).all gapColumn = true := by
  decide +kernel

private theorem checked_06 : (List.range' 1536 256).all gapColumn = true := by
  decide +kernel

private theorem checked_07 : (List.range' 1792 256).all gapColumn = true := by
  decide +kernel

private theorem checked_08 : (List.range' 2048 256).all gapColumn = true := by
  decide +kernel

private theorem checked_09 : (List.range' 2304 256).all gapColumn = true := by
  decide +kernel

private theorem checked_10 : (List.range' 2560 256).all gapColumn = true := by
  decide +kernel

private theorem checked_11 : (List.range' 2816 256).all gapColumn = true := by
  decide +kernel

private theorem checked_12 : (List.range' 3072 256).all gapColumn = true := by
  decide +kernel

private theorem checked_13 : (List.range' 3328 256).all gapColumn = true := by
  decide +kernel

private theorem checked_14 : (List.range' 3584 256).all gapColumn = true := by
  decide +kernel

private theorem checked_15 : (List.range' 3840 256).all gapColumn = true := by
  decide +kernel

private theorem checked_16 : (List.range' 4096 256).all gapColumn = true := by
  decide +kernel

private theorem checked_17 : (List.range' 4352 256).all gapColumn = true := by
  decide +kernel

private theorem checked_18 : (List.range' 4608 256).all gapColumn = true := by
  decide +kernel

private theorem checked_19 : (List.range' 4864 73).all gapColumn = true := by
  decide +kernel

private theorem all_gaps_checked {w : ℕ} (hw : w ≤ 4936) : gapColumn w = true := by
  have hPage : w / 256 < 20 := by omega
  interval_cases h : w / 256
  · exact gap_column_at checked_00 (by omega) (by omega)
  · exact gap_column_at checked_01 (by omega) (by omega)
  · exact gap_column_at checked_02 (by omega) (by omega)
  · exact gap_column_at checked_03 (by omega) (by omega)
  · exact gap_column_at checked_04 (by omega) (by omega)
  · exact gap_column_at checked_05 (by omega) (by omega)
  · exact gap_column_at checked_06 (by omega) (by omega)
  · exact gap_column_at checked_07 (by omega) (by omega)
  · exact gap_column_at checked_08 (by omega) (by omega)
  · exact gap_column_at checked_09 (by omega) (by omega)
  · exact gap_column_at checked_10 (by omega) (by omega)
  · exact gap_column_at checked_11 (by omega) (by omega)
  · exact gap_column_at checked_12 (by omega) (by omega)
  · exact gap_column_at checked_13 (by omega) (by omega)
  · exact gap_column_at checked_14 (by omega) (by omega)
  · exact gap_column_at checked_15 (by omega) (by omega)
  · exact gap_column_at checked_16 (by omega) (by omega)
  · exact gap_column_at checked_17 (by omega) (by omega)
  · exact gap_column_at checked_18 (by omega) (by omega)
  · exact gap_column_at checked_19 (by omega) (by omega)

/-- The gap to the next binary multiple is at least a fixed fraction of
that multiple throughout the admissible eleven exponent window. -/
private theorem binary_gap_lower_bound {e w : ℕ}
    (he : e ∈ ({1574, 1646, 1658, 1906, 1954} : Finset ℕ)) (hw : w ≤ 4936) :
    (2 : ℕ) ^ w ≤ 2 ^ 16 * binaryGap e w := by
  have heList : e ∈ exponentList := by
    simpa only [exponentList, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
      List.not_mem_nil, or_false] using he
  exact of_decide_eq_true (List.all_eq_true.mp (all_gaps_checked hw) e heList)

/-- Consequently the eleven recipient's binary power is bounded by its
supplier cofactor times a numerical constant. -/
theorem eleven_recipient_binary_power_le {e w s y r k : ℕ}
    (he : e ∈ ({1574, 1646, 1658, 1906, 1954} : Finset ℕ)) (hw : w ≤ 4936)
    (hs : 0 < s) (hk : 0 < k)
    (hY : s * y = (1 + 11 ^ e) / 122) (hLink : y + 1 = r * k)
    (hPower : 2 ^ w ∣ r + 1) : 2 ^ w ≤ 2 ^ 17 * s * k := by
  let Y := (1 + 11 ^ e) / 122
  let M := (2 : ℕ) ^ w
  let D := s * (k + 1)
  have hDPos : 0 < D := Nat.mul_pos hs (Nat.succ_pos _)
  have hEq : Y + D = (s * k) * (r + 1) := by
    change s * y = Y at hY
    rw [← hY]
    dsimp only [D]
    calc
      s * y + s * (k + 1) = s * ((y + 1) + k) := by ring
      _ = _ := by rw [hLink]; ring
  have hZero : (Y + D) % M = 0 := by
    apply Nat.dvd_iff_mod_eq_zero.mp
    rw [hEq]
    exact hPower.mul_left (s * k)
  have hNear : M ≤ Y % M + D := by
    by_contra! hLT
    have hDLt : D < M := (Nat.le_add_left _ _).trans_lt hLT
    rw [Nat.add_mod, Nat.mod_eq_of_lt hDLt, Nat.mod_eq_of_lt hLT] at hZero
    exact (ne_of_gt (lt_of_lt_of_le hDPos (Nat.le_add_left _ _))) hZero
  have hD : binaryGap e w ≤ D := by
    change M - Y % M ≤ D
    omega
  calc
    2 ^ w ≤ 2 ^ 16 * binaryGap e w := binary_gap_lower_bound he hw
    _ ≤ 2 ^ 16 * D := Nat.mul_le_mul_left _ hD
    _ ≤ 2 ^ 16 * (s * (2 * k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega : k + 1 ≤ 2 * k))
    _ = 2 ^ 17 * s * k := by
      rw [show (2 : ℕ) ^ 17 = 2 ^ 16 * 2 from pow_succ _ _]
      ac_rfl

#print axioms eleven_recipient_binary_power_le

end OMA.Erdos1052Z11ElevenSuccessorBinaryGapThrough1954
