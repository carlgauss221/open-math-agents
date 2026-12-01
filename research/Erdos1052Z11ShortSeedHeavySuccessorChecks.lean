import Erdos1052Z11ShortSeedHeavySuccessorChecks00
import Erdos1052Z11ShortSeedHeavySuccessorChecks01
import Erdos1052Z11ShortSeedHeavySuccessorChecks02
import Erdos1052Z11ShortSeedHeavySuccessorChecks10
import Erdos1052Z11ShortSeedHeavySuccessorChecks11
import Erdos1052Z11ShortSeedHeavySuccessorChecks12
import Erdos1052Z11FarShortElevenSlices
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11ShortSeedHeavySuccessorKernel

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarShortElevenSeedShapes (all_of_slices)

private theorem checked_0 :
    (List.range' 90 60).all (smallSeedSuccessorCheck 57541523965341613) = true := by
  apply all_of_slices (size := 5) (parts := 12)
  · decide
  · decide
  · intro i hi
    interval_cases i
    · exact small_seed_heavy_slice_0_00
    · exact small_seed_heavy_slice_0_01
    · exact small_seed_heavy_slice_0_02
    · exact small_seed_heavy_slice_0_03
    · exact small_seed_heavy_slice_0_04
    · exact small_seed_heavy_slice_0_05
    · exact small_seed_heavy_slice_0_06
    · exact small_seed_heavy_slice_0_07
    · exact small_seed_heavy_slice_0_08
    · exact small_seed_heavy_slice_0_09
    · exact small_seed_heavy_slice_0_10
    · exact small_seed_heavy_slice_0_11

private theorem checked_1 :
    (List.range' 90 60).all (smallSeedSuccessorCheck 57541523968855453) = true := by
  apply all_of_slices (size := 5) (parts := 12)
  · decide
  · decide
  · intro i hi
    interval_cases i
    · exact small_seed_heavy_slice_1_00
    · exact small_seed_heavy_slice_1_01
    · exact small_seed_heavy_slice_1_02
    · exact small_seed_heavy_slice_1_03
    · exact small_seed_heavy_slice_1_04
    · exact small_seed_heavy_slice_1_05
    · exact small_seed_heavy_slice_1_06
    · exact small_seed_heavy_slice_1_07
    · exact small_seed_heavy_slice_1_08
    · exact small_seed_heavy_slice_1_09
    · exact small_seed_heavy_slice_1_10
    · exact small_seed_heavy_slice_1_11

theorem small_seed_successor_check_of_weight {b a : ℕ} (hb : b ∈ partners)
    (ha : 90 ≤ a) (haHi : a < 150) : smallSeedSuccessorCheck b a = true := by
  have haList : a ∈ List.range' 90 60 := List.mem_range'_1.mpr ⟨ha, haHi⟩
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact List.all_eq_true.mp checked_0 a haList
  · exact List.all_eq_true.mp checked_1 a haList

#print axioms small_seed_successor_check_of_weight

end OMA.Erdos1052Z11ShortSeedHeavySuccessorKernel
