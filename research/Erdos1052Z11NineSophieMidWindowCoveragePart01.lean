import Erdos1052Z11NineSophieMidWindowCatalogData

namespace OMA.Erdos1052Z11NineSophieMidWindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private def midPage05 : List ℕ :=
  [22511, 22531, 22567, 22573, 22643, 22691, 22709, 22739, 22783, 22811, 22853, 22943, 22961, 22973]

private theorem mid_page_05_exact :
    (nearBinaryPrimeIndexRange 22500 500).filter avoidsMidCatalogs = midPage05 := by
  have hSlice : midExcluded.filter (midPrimeInterval 22500 500) =
      [22501, 22541, 22543, 22549, 22571, 22613, 22619, 22621, 22639, 22651, 22669, 22679, 22697, 22717,
   22721, 22741, 22751, 22769, 22777, 22787, 22807, 22817, 22859, 22861, 22871, 22877, 22921, 22937,
   22963, 22993, 22637, 22699, 22727, 22901, 22907] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage06 : List ℕ :=
  [23053, 23081, 23087, 23099, 23117, 23203, 23279, 23291, 23297, 23311, 23321]

private theorem mid_page_06_exact :
    (nearBinaryPrimeIndexRange 23000 500).filter avoidsMidCatalogs = midPage06 := by
  have hSlice : midExcluded.filter (midPrimeInterval 23000 500) =
      [23003, 23011, 23021, 23027, 23029, 23039, 23041, 23057, 23059, 23063, 23071, 23131, 23159, 23167,
   23173, 23189, 23197, 23201, 23251, 23269, 23293, 23327, 23333, 23339, 23357, 23371, 23399, 23417,
   23431, 23447, 23459, 23473, 23497, 23017, 23143, 23209, 23227, 23369] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage07 : List ℕ :=
  [23509, 23531, 23539, 23603, 23623, 23633, 23747, 23753, 23893, 23911, 23971, 23981]

private theorem mid_page_07_exact :
    (nearBinaryPrimeIndexRange 23500 500).filter avoidsMidCatalogs = midPage07 := by
  have hSlice : midExcluded.filter (midPrimeInterval 23500 500) =
      [23537, 23549, 23557, 23563, 23581, 23593, 23599, 23609, 23627, 23629, 23663, 23669, 23671, 23677,
   23687, 23689, 23719, 23741, 23743, 23761, 23767, 23773, 23789, 23801, 23813, 23819, 23827, 23831,
   23833, 23857, 23869, 23873, 23887, 23899, 23909, 23929, 23957, 23977, 23993, 23561, 23567, 23879,
   23917] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage08 : List ℕ :=
  [24049, 24061, 24109, 24179, 24181, 24239, 24317, 24329, 24373, 24391]

private theorem mid_page_08_exact :
    (nearBinaryPrimeIndexRange 24000 500).filter avoidsMidCatalogs = midPage08 := by
  have hSlice : midExcluded.filter (midPrimeInterval 24000 500) =
      [24001, 24023, 24029, 24043, 24071, 24077, 24083, 24091, 24103, 24107, 24113, 24121, 24133, 24197,
   24223, 24229, 24247, 24251, 24337, 24359, 24371, 24379, 24407, 24413, 24419, 24421, 24439, 24443,
   24469, 24473, 24481, 24007, 24019, 24097, 24137, 24151, 24169, 24203, 24281, 24499] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage09 : List ℕ :=
  [24533, 24623, 24659, 24697, 24733, 24809, 24847, 24889, 24907, 24919, 24971, 24977]

private theorem mid_page_09_exact :
    (nearBinaryPrimeIndexRange 24500 500).filter avoidsMidCatalogs = midPage09 := by
  have hSlice : midExcluded.filter (midPrimeInterval 24500 500) =
      [24509, 24517, 24527, 24547, 24571, 24593, 24611, 24631, 24671, 24677, 24683, 24691, 24709, 24749,
   24763, 24767, 24781, 24793, 24799, 24821, 24841, 24851, 24859, 24877, 24917, 24943, 24953, 24967,
   24979, 24551, 24923, 24989] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

def midWindowPart01 : List ℕ :=
  midPage05 ++ (midPage06 ++ (midPage07 ++ (midPage08 ++ midPage09)))

theorem mid_window_part_01_exact :
    (nearBinaryPrimeIndexRange 22500 2500).filter avoidsMidCatalogs = midWindowPart01 := by
  unfold midWindowPart01
  have hTail3 : (nearBinaryPrimeIndexRange 24000 1000).filter avoidsMidCatalogs =
      midPage08 ++ midPage09 :=
    mid_filtered_range_join (start := 24000) (left := 500) (right := 500)
      (middle := 24500) (length := 1000) rfl rfl mid_page_08_exact mid_page_09_exact
  have hTail2 : (nearBinaryPrimeIndexRange 23500 1500).filter avoidsMidCatalogs =
      midPage07 ++ (midPage08 ++ midPage09) :=
    mid_filtered_range_join (start := 23500) (left := 500) (right := 1000)
      (middle := 24000) (length := 1500) rfl rfl mid_page_07_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 23000 2000).filter avoidsMidCatalogs =
      midPage06 ++ (midPage07 ++ (midPage08 ++ midPage09)) :=
    mid_filtered_range_join (start := 23000) (left := 500) (right := 1500)
      (middle := 23500) (length := 2000) rfl rfl mid_page_06_exact hTail2
  exact mid_filtered_range_join (start := 22500) (left := 500) (right := 2000)
      (middle := 23000) (length := 2500) rfl rfl mid_page_05_exact hTail1

#print axioms mid_window_part_01_exact

end OMA.Erdos1052Z11NineSophieMidWindowCatalog
