import Erdos1052Z11EightGapTraversal
import Erdos1052Z11TenPrefixRowsCommon

namespace OMA.Erdos1052Z11EightGapRows

open OMA.Erdos1052Z11EightGapTraversal (headGapCheck)
open OMA.Erdos1052Z11TenPrefixHeads (tenPrefixHeads)
open OMA.Erdos1052Z11TenPrefixRows (headAt head_at_index)

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem first_range_000 (i : Fin 8) :
    headGapCheck 57541523965341613 (headAt 57541523965341613 (0 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem first_range_008 (i : Fin 8) :
    headGapCheck 57541523965341613 (headAt 57541523965341613 (8 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem first_range_016 (i : Fin 8) :
    headGapCheck 57541523965341613 (headAt 57541523965341613 (16 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem first_range_024 (i : Fin 8) :
    headGapCheck 57541523965341613 (headAt 57541523965341613 (24 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem first_range_032 (i : Fin 8) :
    headGapCheck 57541523965341613 (headAt 57541523965341613 (32 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem first_range_040 (i : Fin 8) :
    headGapCheck 57541523965341613 (headAt 57541523965341613 (40 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem first_range_048 (i : Fin 8) :
    headGapCheck 57541523965341613 (headAt 57541523965341613 (48 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem first_range_056 (i : Fin 8) :
    headGapCheck 57541523965341613 (headAt 57541523965341613 (56 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem first_range_064 (i : Fin 8) :
    headGapCheck 57541523965341613 (headAt 57541523965341613 (64 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem first_range_072 (i : Fin 8) :
    headGapCheck 57541523965341613 (headAt 57541523965341613 (72 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem first_range_080 (i : Fin 8) :
    headGapCheck 57541523965341613 (headAt 57541523965341613 (80 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem first_range_088 (i : Fin 8) :
    headGapCheck 57541523965341613 (headAt 57541523965341613 (88 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem first_range_096 (i : Fin 8) :
    headGapCheck 57541523965341613 (headAt 57541523965341613 (96 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem first_range_104 (i : Fin 2) :
    headGapCheck 57541523965341613 (headAt 57541523965341613 (104 + i.val)) = true := by
  fin_cases i <;> decide +kernel

private theorem check_slice {b lo len : ℕ}
    (hSlice : ∀ j : Fin len, headGapCheck b (headAt b (lo + j.val)) = true)
    (i : ℕ) (hLo : lo ≤ i) (hHi : i < lo + len) : headGapCheck b (headAt b i) = true := by
  let j : Fin len := ⟨i - lo, by omega⟩
  have hIdx : lo + j.val = i := by simp only [j]; omega
  simpa only [hIdx] using hSlice j

theorem first_gap_checked (i : Fin (tenPrefixHeads 57541523965341613).length) :
    headGapCheck 57541523965341613 ((tenPrefixHeads 57541523965341613).get i) = true := by
  rw [← head_at_index]
  have hMax := i.isLt
  change i.val < 106 at hMax
  by_cases h0 : i.val < 8
  · exact check_slice first_range_000 i.val (by omega) (by omega)
  by_cases h1 : i.val < 16
  · exact check_slice first_range_008 i.val (by omega) (by omega)
  by_cases h2 : i.val < 24
  · exact check_slice first_range_016 i.val (by omega) (by omega)
  by_cases h3 : i.val < 32
  · exact check_slice first_range_024 i.val (by omega) (by omega)
  by_cases h4 : i.val < 40
  · exact check_slice first_range_032 i.val (by omega) (by omega)
  by_cases h5 : i.val < 48
  · exact check_slice first_range_040 i.val (by omega) (by omega)
  by_cases h6 : i.val < 56
  · exact check_slice first_range_048 i.val (by omega) (by omega)
  by_cases h7 : i.val < 64
  · exact check_slice first_range_056 i.val (by omega) (by omega)
  by_cases h8 : i.val < 72
  · exact check_slice first_range_064 i.val (by omega) (by omega)
  by_cases h9 : i.val < 80
  · exact check_slice first_range_072 i.val (by omega) (by omega)
  by_cases h10 : i.val < 88
  · exact check_slice first_range_080 i.val (by omega) (by omega)
  by_cases h11 : i.val < 96
  · exact check_slice first_range_088 i.val (by omega) (by omega)
  by_cases h12 : i.val < 104
  · exact check_slice first_range_096 i.val (by omega) (by omega)
  exact check_slice first_range_104 i.val (by omega) (by omega)

end OMA.Erdos1052Z11EightGapRows
