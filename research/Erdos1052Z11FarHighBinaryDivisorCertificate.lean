import Erdos1052Z11FarHighBinaryDivisorRows00
import Erdos1052Z11FarHighBinaryDivisorRows05
import Erdos1052Z11FarHighBinaryDivisorRows10
import Erdos1052Z11FarHighBinaryDivisorRows15
import Erdos1052Z11FarHighBinaryDivisorRows20
import Erdos1052Z11FarHighBinaryDivisorRows25
import Erdos1052Z11FarHighBinaryDivisorRows30
import Erdos1052Z11FarHighBinaryDivisorRows35
import Erdos1052Z11FarHighBinaryDivisorRows40
import Erdos1052Z11FarHighBinaryDivisorRows45
import Erdos1052Z11FarHighBinaryDivisorRows50

namespace OMA.Erdos1052Z11FarHighBinaryDivisorCertificate

set_option maxRecDepth 12000

private theorem page_check_of_range {start count i : ℕ}
    (h : (List.range' start count).all farHighBinaryPageCheck = true)
    (hLo : start ≤ i) (hHi : i < start + count) :
    farHighBinaryPageCheck i = true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨hLo, hHi⟩)

private theorem far_high_binary_page_checked {i : ℕ} (hi : i < 55) :
    farHighBinaryPageCheck i = true := by
  by_cases h0 : i < 5
  · exact page_check_of_range far_high_binary_pages_0_checked (by omega) (by omega)
  by_cases h5 : i < 10
  · exact page_check_of_range far_high_binary_pages_5_checked (by omega) (by omega)
  by_cases h10 : i < 15
  · exact page_check_of_range far_high_binary_pages_10_checked (by omega) (by omega)
  by_cases h15 : i < 20
  · exact page_check_of_range far_high_binary_pages_15_checked (by omega) (by omega)
  by_cases h20 : i < 25
  · exact page_check_of_range far_high_binary_pages_20_checked (by omega) (by omega)
  by_cases h25 : i < 30
  · exact page_check_of_range far_high_binary_pages_25_checked (by omega) (by omega)
  by_cases h30 : i < 35
  · exact page_check_of_range far_high_binary_pages_30_checked (by omega) (by omega)
  by_cases h35 : i < 40
  · exact page_check_of_range far_high_binary_pages_35_checked (by omega) (by omega)
  by_cases h40 : i < 45
  · exact page_check_of_range far_high_binary_pages_40_checked (by omega) (by omega)
  by_cases h45 : i < 50
  · exact page_check_of_range far_high_binary_pages_45_checked (by omega) (by omega)
  exact page_check_of_range far_high_binary_pages_50_checked (by omega) (by omega)

theorem far_high_binary_survivor_count : farHighBinarySurvivors.length = 565 := by
  decide +kernel

theorem far_high_binary_witness_count : farHighBinaryWitnesses.length = 739 := by
  decide +kernel

/-- Every admissible prime index in the high window belongs to the survivor
list or has a checked small divisor of its normalized binary seed. -/
theorem far_high_binary_half_index_cases {s : ℕ}
    (hs : s.Prime) (hLo : 24247 ≤ s) (hHi : s < 52109)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) :
    s ∈ farHighBinarySurvivors ∨ ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
  let i := (s - 24247) / 512
  have hi : i < 55 := by dsimp only [i]; omega
  have hStart : 24247 + 512 * i ≤ s := by dsimp only [i]; omega
  have hEnd : s < 24247 + 512 * i + 512 := by dsimp only [i]; omega
  have hPage := far_high_binary_page_checked hi
  change farHighBinarySliceCheck (24247 + 512 * i) (farHighBinarySliceData i).1
    (farHighBinarySliceData i).2 = true at hPage
  rcases far_high_binary_slice_cases_of_checked hPage hs hLo hHi hMod hStart hEnd with
    hSurvivor | hDivisor
  · apply Or.inl
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hSurvivor⟩
  · exact Or.inr hDivisor

#print axioms far_high_binary_survivor_count
#print axioms far_high_binary_witness_count
#print axioms far_high_binary_half_index_cases

end OMA.Erdos1052Z11FarHighBinaryDivisorCertificate
