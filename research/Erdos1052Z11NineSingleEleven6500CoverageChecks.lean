import Erdos1052Z11NineSingleElevenFermatCoverageChecks
import Erdos1052Z11NineSingleEleven6500Indices

namespace OMA.Erdos1052Z11NineSingleEleven6500Coverage

open OMA.Erdos1052Z11NineSingleEleven6500Indices (singleEleven6500Indices)
open OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck (nearPrimeElevenIndexPass)
open OMA.Erdos1052Z11NineSingleElevenExtraPeriodicRows (elevenExtraIndexPass)
open OMA.Erdos1052Z11NearElevenSmallDivisorData (divisorRowsPart00)
open OMA.Erdos1052Z11SingleElevenObstructionData (singleElevenObstructionsPart00)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000

private def oldIndexSlice : List ℕ :=
  [5003, 5011, 5023, 5039, 5051, 5107, 5113, 5119, 5147, 5167, 5197, 5231,
   5261, 5323, 5347, 5387, 5417, 5441, 5443, 5449, 5471, 5503, 5507, 5527,
   5531, 5563, 5569, 5573, 5591, 5653, 5659, 5669, 5689, 5693, 5717, 5741,
   5779, 5783, 5791, 5843, 5849, 5861, 5869, 5879, 5881, 5923, 5939, 5953,
   5981, 5987, 6007, 6037, 6047, 6079, 6101, 6113, 6121, 6131, 6197, 6211,
   6229, 6247, 6269, 6343, 6359, 6367, 6449, 6469, 6473, 6521]

private theorem oldIndexSlice_eq : (divisorRowsPart00.indices.drop 297).take 70 = oldIndexSlice :=
  beq_iff_eq.mp (by decide +kernel : ((divisorRowsPart00.indices.drop 297).take 70 == oldIndexSlice) = true)

private def obstructionIndexSlice : List ℕ :=
  [5303, 5309, 5351, 5399, 5431, 5519, 5623, 5641, 5737, 5743, 6043, 6143,
   6203, 6257, 6287, 6317, 6323, 6329, 6353, 6427]

private theorem obstructionIndexSlice_eq : (singleElevenObstructionsPart00.indices.drop 57).take 20 = obstructionIndexSlice :=
  beq_iff_eq.mp (by decide +kernel : ((singleElevenObstructionsPart00.indices.drop 57).take 20 == obstructionIndexSlice) = true)

private def coverageCheck (t : ℕ) : Bool :=
  !nearPrimeElevenIndexPass t || !elevenExtraIndexPass t ||
    oldIndexSlice.contains t || obstructionIndexSlice.contains t ||
    singleEleven6500Indices.contains t

private def coverageWindow (start length : ℕ) : Bool :=
  (List.range' start length).all coverageCheck

private theorem coverage_window_join {start left right middle length : ℕ}
    (hMiddle : start + left = middle) (hLength : left + right = length)
    (hLeft : coverageWindow start left = true) (hRight : coverageWindow middle right = true) :
    coverageWindow start length = true := by
  unfold coverageWindow at *
  rw [← hLength, ← List.range'_append_1, hMiddle, List.all_append, hLeft, hRight]
  rfl

private theorem coverage_5001_5321 : coverageWindow 5001 320 = true := by
  decide +kernel

private theorem coverage_5321_5641 : coverageWindow 5321 320 = true := by
  decide +kernel

private theorem coverage_5641_5961 : coverageWindow 5641 320 = true := by
  decide +kernel

private theorem coverage_5961_6281 : coverageWindow 5961 320 = true := by
  decide +kernel

private theorem coverage_6281_6547 : coverageWindow 6281 266 = true := by
  decide +kernel

private theorem coverage_5001_5641 : coverageWindow 5001 640 = true :=
  coverage_window_join (start := 5001) (left := 320) (right := 320)
    (middle := 5321) (length := 640) rfl rfl coverage_5001_5321 coverage_5321_5641

private theorem coverage_5961_6547 : coverageWindow 5961 586 = true :=
  coverage_window_join (start := 5961) (left := 320) (right := 266)
    (middle := 6281) (length := 586) rfl rfl coverage_5961_6281 coverage_6281_6547

private theorem coverage_5641_6547 : coverageWindow 5641 906 = true :=
  coverage_window_join (start := 5641) (left := 320) (right := 586)
    (middle := 5961) (length := 906) rfl rfl coverage_5641_5961 coverage_5961_6547

private theorem coverage_all : coverageWindow 5001 1546 = true :=
  coverage_window_join (start := 5001) (left := 640) (right := 906)
    (middle := 5641) (length := 1546) rfl rfl coverage_5001_5641 coverage_5641_6547

theorem single_eleven_6500_index_coverage {t : ℕ}
    (hLo : 5001 ≤ t) (hHi : t ≤ 6546)
    (hOld : nearPrimeElevenIndexPass t = true) (hExtra : elevenExtraIndexPass t = true) :
    t ∈ divisorRowsPart00.indices ∨ t ∈ singleElevenObstructionsPart00.indices ∨
      t ∈ singleEleven6500Indices := by
  have hRange : t ∈ List.range' 5001 1546 := List.mem_range'_1.mpr ⟨hLo, by omega⟩
  have hRow := List.all_eq_true.mp coverage_all t hRange
  simp only [coverageCheck, hOld, hExtra, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hRow
  rcases hRow with (hOldDirect | hObstruction) | hFermat
  · have hMem := List.contains_iff_mem.mp hOldDirect
    rw [← oldIndexSlice_eq] at hMem
    exact Or.inl (List.drop_subset _ _ (List.take_subset _ _ hMem))
  · have hMem := List.contains_iff_mem.mp hObstruction
    rw [← obstructionIndexSlice_eq] at hMem
    exact Or.inr (Or.inl (List.drop_subset _ _ (List.take_subset _ _ hMem)))
  · exact Or.inr (Or.inr (List.contains_iff_mem.mp hFermat))

#print axioms single_eleven_6500_index_coverage

end OMA.Erdos1052Z11NineSingleEleven6500Coverage
