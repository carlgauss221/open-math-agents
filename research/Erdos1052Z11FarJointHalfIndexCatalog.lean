import Erdos1052Z11FarJointHalfIndexCounts
import Erdos1052Z11FarJointHalfIndexRowsChecked

namespace OMA.Erdos1052Z11FarJointHalfIndexCatalog

open OMA.Erdos1052Z11FarMiddleBinaryCatalog (farMiddleBinaryHalfIndices)
open OMA.Erdos1052Z11ElevenHalfPrimesBelow15369 (elevenHalfPrimesBelow15369)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem power_window_iff {a b k Y : ℕ}
    (hLower : (2 : ℕ) ^ k ≤ Y) (hUpper : Y < 2 ^ (k + 1)) :
    ((2 : ℕ) ^ a ≤ Y ∧ Y < 2 ^ b) ↔ a ≤ k ∧ k < b := by
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · by_contra! h
      exact hUpper.not_ge ((Nat.pow_le_pow_right Nat.zero_lt_two (Nat.succ_le_of_lt h)).trans ha)
    · by_contra! h
      exact hb.not_ge ((Nat.pow_le_pow_right Nat.zero_lt_two h).trans hLower)
  · rintro ⟨ha, hb⟩
    exact ⟨(Nat.pow_le_pow_right Nat.zero_lt_two ha).trans hLower,
      hUpper.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.succ_le_of_lt hb))⟩

private theorem checked_row_binary_mem_iff {row : FarJointHalfIndexRow}
    (hRow : row ∈ farJointHalfIndexRows) (s : ℕ) :
    s ∈ row.binaryIndices ↔ s ∈ farMiddleBinaryHalfIndices ∧
      74 * s ≤ 512 * row.elevenIndex + 97752 ∧
      166 * row.elevenIndex < 24 * s - 15720 ∧
      (2 : ℕ) ^ (s - 1320) ≤ 1 + 11 ^ (2 * row.elevenIndex) ∧
      1 + 11 ^ (2 * row.elevenIndex) < 2 ^ (s - 655) := by
  obtain ⟨hBand, hEq⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp far_joint_half_index_rows_checked row hRow)
  obtain ⟨hLower, hUpper⟩ : (2 : ℕ) ^ row.logFloor ≤ 1 + 11 ^ (2 * row.elevenIndex) ∧
      1 + 11 ^ (2 * row.elevenIndex) < 2 ^ (row.logFloor + 1) := of_decide_eq_true hBand
  have hComputed : farJointComputedBinaryIndices row = row.binaryIndices := of_decide_eq_true hEq
  have hWindow := power_window_iff (a := s - 1320) (b := s - 655) hLower hUpper
  constructor
  · intro hs
    have hsComputed : s ∈ farJointComputedBinaryIndices row := hComputed.symm ▸ hs
    obtain ⟨hLinear, hLog⟩ := List.mem_filter.mp hsComputed
    obtain ⟨hs, hLinear⟩ := List.mem_filter.mp hLinear
    obtain ⟨hLo, hHi⟩ := of_decide_eq_true hLinear
    exact ⟨hs, hLo, hHi, hWindow.mpr (of_decide_eq_true hLog)⟩
  · rintro ⟨hs, hLo, hHi, hPow⟩
    have hsComputed : s ∈ farJointComputedBinaryIndices row :=
      List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨hs, decide_eq_true ⟨hLo, hHi⟩⟩, decide_eq_true (hWindow.mp hPow)⟩
    exact hComputed ▸ hsComputed

/-- The finite list is exactly the set of catalog pairs satisfying the
window and both the linear and power constraints. -/
theorem far_joint_half_index_pair_mem_iff {s t : ℕ} :
    (s, t) ∈ farJointHalfIndexPairs ↔
      s ∈ farMiddleBinaryHalfIndices ∧ t ∈ elevenHalfPrimesBelow15369 ∧
      1861 ≤ t ∧ t ≤ 3401 ∧ 74 * s ≤ 512 * t + 97752 ∧ 166 * t < 24 * s - 15720 ∧
      (2 : ℕ) ^ (s - 1320) ≤ 1 + 11 ^ (2 * t) ∧ 1 + 11 ^ (2 * t) < 2 ^ (s - 655) := by
  constructor
  · intro hp
    obtain ⟨row, hRow, hEntry⟩ := List.mem_flatMap.mp hp
    obtain ⟨a, ha, hPair⟩ := List.mem_map.mp hEntry
    obtain ⟨haEq, htEq⟩ : a = s ∧ row.elevenIndex = t := Prod.mk.inj hPair
    subst a
    subst t
    have htRows : row.elevenIndex ∈ farJointHalfIndexRows.map FarJointHalfIndexRow.elevenIndex :=
      List.mem_map.mpr ⟨row, hRow, rfl⟩
    have htWindow : row.elevenIndex ∈ elevenHalfPrimesBelow15369.filter
        (fun t => decide (1861 ≤ t ∧ t ≤ 3401)) :=
      far_joint_eleven_rows_cover ▸ htRows
    obtain ⟨ht, hRange⟩ := List.mem_filter.mp htWindow
    obtain ⟨htLo, htHi⟩ := of_decide_eq_true hRange
    obtain ⟨hs, hLinearLo, hLinearHi, hPow⟩ := (checked_row_binary_mem_iff hRow s).mp ha
    exact ⟨hs, ht, htLo, htHi, hLinearLo, hLinearHi, hPow⟩
  · rintro ⟨hs, ht, htLo, htHi, hLinearLo, hLinearHi, hPow⟩
    have htWindow : t ∈ elevenHalfPrimesBelow15369.filter
        (fun t => decide (1861 ≤ t ∧ t ≤ 3401)) :=
      List.mem_filter.mpr ⟨ht, decide_eq_true ⟨htLo, htHi⟩⟩
    rw [← far_joint_eleven_rows_cover] at htWindow
    obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp htWindow
    have hsRow := (checked_row_binary_mem_iff hRow s).mpr ⟨hs, hLinearLo, hLinearHi, hPow⟩
    exact List.mem_flatMap.mpr ⟨row, hRow, List.mem_map.mpr ⟨s, hsRow, rfl⟩⟩

theorem far_joint_half_index_pair_mem {s t : ℕ}
    (hs : s ∈ farMiddleBinaryHalfIndices) (ht : t ∈ elevenHalfPrimesBelow15369)
    (htLo : 1861 ≤ t) (htHi : t ≤ 3401) (hLinearLo : 74 * s ≤ 512 * t + 97752)
    (hLinearHi : 166 * t < 24 * s - 15720)
    (hPow : (2 : ℕ) ^ (s - 1320) ≤ 1 + 11 ^ (2 * t) ∧ 1 + 11 ^ (2 * t) < 2 ^ (s - 655)) :
    (s, t) ∈ farJointHalfIndexPairs :=
  far_joint_half_index_pair_mem_iff.mpr ⟨hs, ht, htLo, htHi, hLinearLo, hLinearHi, hPow⟩

#print axioms far_joint_half_index_pair_mem_iff
#print axioms far_joint_half_index_pair_mem

end OMA.Erdos1052Z11FarJointHalfIndexCatalog
