import Erdos1052Z11FarMiddleBinaryDivisorRows00
import Erdos1052Z11FarMiddleBinaryDivisorRows05
import Erdos1052Z11FarMiddleBinaryDivisorRows10
import Erdos1052Z11FarMiddleBinaryDivisorRows15

namespace OMA.Erdos1052Z11FarMiddleBinaryDivisorCertificate

set_option maxRecDepth 12000

private theorem page_check_of_range {start count i : ℕ}
    (h : (List.range' start count).all farMiddleBinaryPageCheck = true)
    (hLo : start ≤ i) (hHi : i < start + count) :
    farMiddleBinaryPageCheck i = true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨hLo, hHi⟩)

private theorem far_middle_binary_page_checked {i : ℕ} (hi : i < 20) :
    farMiddleBinaryPageCheck i = true := by
  by_cases h0 : i < 5
  · exact page_check_of_range far_middle_binary_pages_0_checked (by omega) (by omega)
  by_cases h5 : i < 10
  · exact page_check_of_range far_middle_binary_pages_5_checked (by omega) (by omega)
  by_cases h10 : i < 15
  · exact page_check_of_range far_middle_binary_pages_10_checked (by omega) (by omega)
  exact page_check_of_range far_middle_binary_pages_15_checked (by omega) (by omega)

theorem far_middle_binary_survivor_count : farMiddleBinarySurvivors.length = 205 := by
  decide +kernel

theorem far_middle_binary_witness_count : farMiddleBinaryWitnesses.length = 311 := by
  decide +kernel

/-- Every admissible prime index in the middle window belongs to the survivor
list or has a checked small divisor of its normalized binary seed. -/
theorem far_middle_binary_half_index_cases {s : ℕ}
    (hs : s.Prime) (hLo : 14203 ≤ s) (hHi : s < 24247)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) :
    s ∈ farMiddleBinarySurvivors ∨ ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
  let i := (s - 14203) / 512
  have hi : i < 20 := by dsimp only [i]; omega
  have hStart : 14203 + 512 * i ≤ s := by dsimp only [i]; omega
  have hEnd : s < 14203 + 512 * i + 512 := by dsimp only [i]; omega
  have hPage := far_middle_binary_page_checked hi
  change farMiddleBinarySliceCheck (14203 + 512 * i) (farMiddleBinarySliceData i).1
    (farMiddleBinarySliceData i).2 = true at hPage
  rcases far_middle_binary_slice_cases_of_checked hPage hs hLo hHi hMod hStart hEnd with
    hSurvivor | hDivisor
  · apply Or.inl
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hSurvivor⟩
  · exact Or.inr hDivisor

#print axioms far_middle_binary_survivor_count
#print axioms far_middle_binary_witness_count
#print axioms far_middle_binary_half_index_cases

end OMA.Erdos1052Z11FarMiddleBinaryDivisorCertificate
