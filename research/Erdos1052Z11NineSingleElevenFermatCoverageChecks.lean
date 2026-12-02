import Erdos1052Z11NineSingleElevenFermatIndices
import Erdos1052Z11NearPrimeElevenPeriodicIndexCheck
import Erdos1052Z11NineSingleElevenExtraPeriodicRows
import Erdos1052Z11NearElevenSmallDivisorDataPart00
import Erdos1052Z11SingleElevenObstructionDataPart00

namespace OMA.Erdos1052Z11NineSingleElevenFermatCoverage

open OMA.Erdos1052Z11NineSingleElevenFermatIndices (singleElevenFermatIndices)
open OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck (nearPrimeElevenIndexPass)
open OMA.Erdos1052Z11NineSingleElevenExtraPeriodicRows (elevenExtraIndexPass)
open OMA.Erdos1052Z11NearElevenSmallDivisorData (divisorRowsPart00)
open OMA.Erdos1052Z11SingleElevenObstructionData (singleElevenObstructionsPart00)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000

private def oldIndexPrefix : List ℕ :=
  [199, 211, 229, 251, 257, 269, 293, 307, 313, 337, 353, 373,
   383, 389, 401, 409, 433, 461, 467, 479, 487, 499, 509, 523,
   541, 547, 563, 577, 601, 617, 619, 631, 643, 653, 661, 683,
   691, 701, 709, 733, 739, 743, 757, 769, 773, 809, 853, 857,
   859, 883, 887, 907, 919, 929, 941, 947, 971, 991, 997, 1009,
   1013, 1019, 1021, 1033, 1039, 1049, 1051, 1063, 1087, 1091, 1093, 1103,
   1109, 1123, 1129, 1163, 1187, 1213, 1217, 1231, 1237, 1249, 1277, 1291,
   1297, 1303, 1321, 1327, 1367, 1399, 1409, 1423, 1429, 1433, 1453, 1489,
   1543, 1549, 1567, 1579, 1609, 1619, 1627, 1637, 1657, 1663, 1667, 1697,
   1721, 1753, 1759, 1777, 1783, 1789, 1823, 1847, 1871, 1879, 1907, 1933,
   1987, 1993, 2017, 2027, 2029, 2069, 2081, 2087, 2099, 2111, 2113, 2129,
   2131, 2153, 2213, 2251, 2267, 2287, 2293, 2309, 2311, 2339, 2351, 2381,
   2383, 2399, 2411, 2467, 2531, 2551, 2579, 2591, 2593, 2647, 2663, 2677,
   2683, 2693, 2711, 2713, 2729, 2741, 2749, 2777, 2791, 2801, 2819, 2833,
   2887, 2903, 2909, 2927, 2953, 2957, 2969, 3001, 3011, 3019, 3023, 3037,
   3041, 3067, 3083, 3089, 3109, 3119, 3121, 3137, 3187, 3203, 3209, 3217,
   3229, 3257, 3259, 3307, 3313, 3319, 3323, 3361, 3371, 3389, 3407, 3413,
   3457, 3467, 3469, 3499, 3511, 3533, 3539, 3547, 3559, 3581, 3583, 3617,
   3631, 3637, 3643, 3691, 3697, 3701, 3709, 3719, 3733, 3739, 3769, 3793,
   3803, 3821, 3823, 3847, 3851, 3853, 3863, 3889, 3907, 3911, 3917, 3929,
   3943, 3967, 3989, 4007, 4019, 4027, 4049, 4057, 4091, 4099, 4127, 4133,
   4139, 4211, 4259, 4261, 4273, 4283, 4297, 4423, 4447, 4463, 4493, 4513,
   4517, 4549, 4561, 4567, 4583, 4591, 4603, 4643, 4649, 4651, 4679, 4691,
   4721, 4729, 4733, 4759, 4783, 4789, 4801, 4813, 4871, 4877, 4889, 4903,
   4909, 4931, 4933, 4957, 4967, 4973, 4987, 4993, 4999]

private def obstructionIndexPrefix : List ℕ :=
  [277, 281, 283, 347, 463, 613, 659, 811, 1117, 1151, 1171, 1201,
   1289, 1439, 1487, 1493, 1523, 1621, 1801, 2011, 2053, 2143, 2377, 2423,
   2459, 2503, 2671, 2687, 2719, 2803, 2963, 2971, 3061, 3251, 3329, 3359,
   3527, 3529, 3767, 3881, 4013, 4021, 4231, 4243, 4271, 4337, 4363, 4409,
   4483, 4507, 4523, 4673, 4703, 4799, 4817, 4861, 4951]

private theorem old_prefix_eq : divisorRowsPart00.indices.take 297 = oldIndexPrefix :=
  beq_iff_eq.mp (by decide +kernel : (divisorRowsPart00.indices.take 297 == oldIndexPrefix) = true)

private theorem obstruction_prefix_eq :
    singleElevenObstructionsPart00.indices.take 57 = obstructionIndexPrefix :=
  beq_iff_eq.mp (by decide +kernel :
    (singleElevenObstructionsPart00.indices.take 57 == obstructionIndexPrefix) = true)

private def coverageCheck (t : ℕ) : Bool :=
  !nearPrimeElevenIndexPass t || !elevenExtraIndexPass t ||
    oldIndexPrefix.contains t || obstructionIndexPrefix.contains t ||
    singleElevenFermatIndices.contains t

private def coverageWindow (start length : ℕ) : Bool :=
  (List.range' start length).all coverageCheck

private theorem coverage_window_join {start left right middle length : ℕ}
    (hMiddle : start + left = middle) (hLength : left + right = length)
    (hLeft : coverageWindow start left = true) (hRight : coverageWindow middle right = true) :
    coverageWindow start length = true := by
  unfold coverageWindow at *
  rw [← hLength, ← List.range'_append_1, hMiddle, List.all_append, hLeft, hRight]
  rfl

private theorem coverage_246_566 : coverageWindow 246 320 = true := by
  decide +kernel

private theorem coverage_566_886 : coverageWindow 566 320 = true := by
  decide +kernel

private theorem coverage_886_1206 : coverageWindow 886 320 = true := by
  decide +kernel

private theorem coverage_1206_1526 : coverageWindow 1206 320 = true := by
  decide +kernel

private theorem coverage_1526_1846 : coverageWindow 1526 320 = true := by
  decide +kernel

private theorem coverage_1846_2166 : coverageWindow 1846 320 = true := by
  decide +kernel

private theorem coverage_2166_2486 : coverageWindow 2166 320 = true := by
  decide +kernel

private theorem coverage_2486_2806 : coverageWindow 2486 320 = true := by
  decide +kernel

private theorem coverage_2806_3126 : coverageWindow 2806 320 = true := by
  decide +kernel

private theorem coverage_3126_3446 : coverageWindow 3126 320 = true := by
  decide +kernel

private theorem coverage_3446_3766 : coverageWindow 3446 320 = true := by
  decide +kernel

private theorem coverage_3766_4086 : coverageWindow 3766 320 = true := by
  decide +kernel

private theorem coverage_4086_4406 : coverageWindow 4086 320 = true := by
  decide +kernel

private theorem coverage_4406_4726 : coverageWindow 4406 320 = true := by
  decide +kernel

private theorem coverage_4726_5001 : coverageWindow 4726 275 = true := by
  decide +kernel

private theorem coverage_566_1206 : coverageWindow 566 640 = true :=
  coverage_window_join (start := 566) (left := 320) (right := 320)
    (middle := 886) (length := 640) rfl rfl coverage_566_886 coverage_886_1206

private theorem coverage_246_1206 : coverageWindow 246 960 = true :=
  coverage_window_join (start := 246) (left := 320) (right := 640)
    (middle := 566) (length := 960) rfl rfl coverage_246_566 coverage_566_1206

private theorem coverage_1206_1846 : coverageWindow 1206 640 = true :=
  coverage_window_join (start := 1206) (left := 320) (right := 320)
    (middle := 1526) (length := 640) rfl rfl coverage_1206_1526 coverage_1526_1846

private theorem coverage_1846_2486 : coverageWindow 1846 640 = true :=
  coverage_window_join (start := 1846) (left := 320) (right := 320)
    (middle := 2166) (length := 640) rfl rfl coverage_1846_2166 coverage_2166_2486

private theorem coverage_1206_2486 : coverageWindow 1206 1280 = true :=
  coverage_window_join (start := 1206) (left := 640) (right := 640)
    (middle := 1846) (length := 1280) rfl rfl coverage_1206_1846 coverage_1846_2486

private theorem coverage_246_2486 : coverageWindow 246 2240 = true :=
  coverage_window_join (start := 246) (left := 960) (right := 1280)
    (middle := 1206) (length := 2240) rfl rfl coverage_246_1206 coverage_1206_2486

private theorem coverage_2486_3126 : coverageWindow 2486 640 = true :=
  coverage_window_join (start := 2486) (left := 320) (right := 320)
    (middle := 2806) (length := 640) rfl rfl coverage_2486_2806 coverage_2806_3126

private theorem coverage_3126_3766 : coverageWindow 3126 640 = true :=
  coverage_window_join (start := 3126) (left := 320) (right := 320)
    (middle := 3446) (length := 640) rfl rfl coverage_3126_3446 coverage_3446_3766

private theorem coverage_2486_3766 : coverageWindow 2486 1280 = true :=
  coverage_window_join (start := 2486) (left := 640) (right := 640)
    (middle := 3126) (length := 1280) rfl rfl coverage_2486_3126 coverage_3126_3766

private theorem coverage_3766_4406 : coverageWindow 3766 640 = true :=
  coverage_window_join (start := 3766) (left := 320) (right := 320)
    (middle := 4086) (length := 640) rfl rfl coverage_3766_4086 coverage_4086_4406

private theorem coverage_4406_5001 : coverageWindow 4406 595 = true :=
  coverage_window_join (start := 4406) (left := 320) (right := 275)
    (middle := 4726) (length := 595) rfl rfl coverage_4406_4726 coverage_4726_5001

private theorem coverage_3766_5001 : coverageWindow 3766 1235 = true :=
  coverage_window_join (start := 3766) (left := 640) (right := 595)
    (middle := 4406) (length := 1235) rfl rfl coverage_3766_4406 coverage_4406_5001

private theorem coverage_2486_5001 : coverageWindow 2486 2515 = true :=
  coverage_window_join (start := 2486) (left := 1280) (right := 1235)
    (middle := 3766) (length := 2515) rfl rfl coverage_2486_3766 coverage_3766_5001

private theorem coverage_all : coverageWindow 246 4755 = true :=
  coverage_window_join (start := 246) (left := 2240) (right := 2515)
    (middle := 2486) (length := 4755) rfl rfl coverage_246_2486 coverage_2486_5001

/-- The arithmetic coverage of the small half-index window. -/
theorem single_eleven_small_index_coverage {t : ℕ}
    (hLo : 246 ≤ t) (hHi : t ≤ 5000)
    (hOld : nearPrimeElevenIndexPass t = true) (hExtra : elevenExtraIndexPass t = true) :
    t ∈ divisorRowsPart00.indices ∨ t ∈ singleElevenObstructionsPart00.indices ∨
      t ∈ singleElevenFermatIndices := by
  have hRange : t ∈ List.range' 246 4755 := List.mem_range'_1.mpr ⟨hLo, by omega⟩
  have hRow := List.all_eq_true.mp coverage_all t hRange
  simp only [coverageCheck, hOld, hExtra, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hRow
  rcases hRow with (hOldDirect | hObstruction) | hFermat
  · have hMem := List.contains_iff_mem.mp hOldDirect
    rw [← old_prefix_eq] at hMem
    exact Or.inl (List.take_subset _ _ hMem)
  · have hMem := List.contains_iff_mem.mp hObstruction
    rw [← obstruction_prefix_eq] at hMem
    exact Or.inr (Or.inl (List.take_subset _ _ hMem))
  · exact Or.inr (Or.inr (List.contains_iff_mem.mp hFermat))

#print axioms single_eleven_small_index_coverage

end OMA.Erdos1052Z11NineSingleElevenFermatCoverage
