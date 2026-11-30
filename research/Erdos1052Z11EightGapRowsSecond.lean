import Erdos1052Z11EightGapTraversal
import Erdos1052Z11TenPrefixRowsCommon

namespace OMA.Erdos1052Z11EightGapRows

open OMA.Erdos1052Z11EightGapTraversal (headGapCheck)
open OMA.Erdos1052Z11TenPrefixHeads (tenPrefixHeads)
open OMA.Erdos1052Z11TenPrefixRows (headAt head_at_index)

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem second_range_000 (i : Fin 8) :
    headGapCheck 57541523968855453 (headAt 57541523968855453 (0 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem second_range_008 (i : Fin 8) :
    headGapCheck 57541523968855453 (headAt 57541523968855453 (8 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem second_range_016 (i : Fin 8) :
    headGapCheck 57541523968855453 (headAt 57541523968855453 (16 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem second_range_024 (i : Fin 8) :
    headGapCheck 57541523968855453 (headAt 57541523968855453 (24 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem second_range_032 (i : Fin 8) :
    headGapCheck 57541523968855453 (headAt 57541523968855453 (32 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem second_range_040 (i : Fin 8) :
    headGapCheck 57541523968855453 (headAt 57541523968855453 (40 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem second_range_048 (i : Fin 8) :
    headGapCheck 57541523968855453 (headAt 57541523968855453 (48 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem second_range_056 (i : Fin 8) :
    headGapCheck 57541523968855453 (headAt 57541523968855453 (56 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem second_range_064 (i : Fin 7) :
    headGapCheck 57541523968855453 (headAt 57541523968855453 (64 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem check_slice {b lo len : ℕ}
    (hSlice : ∀ j : Fin len, headGapCheck b (headAt b (lo + j.val)) = true)
    (i : ℕ) (hLo : lo ≤ i) (hHi : i < lo + len) : headGapCheck b (headAt b i) = true := by
  let j : Fin len := ⟨i - lo, by omega⟩
  have hIdx : lo + j.val = i := by simp only [j]; omega
  simpa only [hIdx] using hSlice j

theorem second_gap_checked (i : Fin (tenPrefixHeads 57541523968855453).length) :
    headGapCheck 57541523968855453 ((tenPrefixHeads 57541523968855453).get i) = true := by
  rw [← head_at_index]
  have hMax := i.isLt
  change i.val < 71 at hMax
  by_cases h0 : i.val < 8
  · exact check_slice second_range_000 i.val (by omega) (by omega)
  by_cases h1 : i.val < 16
  · exact check_slice second_range_008 i.val (by omega) (by omega)
  by_cases h2 : i.val < 24
  · exact check_slice second_range_016 i.val (by omega) (by omega)
  by_cases h3 : i.val < 32
  · exact check_slice second_range_024 i.val (by omega) (by omega)
  by_cases h4 : i.val < 40
  · exact check_slice second_range_032 i.val (by omega) (by omega)
  by_cases h5 : i.val < 48
  · exact check_slice second_range_040 i.val (by omega) (by omega)
  by_cases h6 : i.val < 56
  · exact check_slice second_range_048 i.val (by omega) (by omega)
  by_cases h7 : i.val < 64
  · exact check_slice second_range_056 i.val (by omega) (by omega)
  exact check_slice second_range_064 i.val (by omega) (by omega)

end OMA.Erdos1052Z11EightGapRows
