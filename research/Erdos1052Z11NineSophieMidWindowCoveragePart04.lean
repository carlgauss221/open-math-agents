import Erdos1052Z11NineSophieMidWindowCatalogData

namespace OMA.Erdos1052Z11NineSophieMidWindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private def midPage20 : List ℕ :=
  [30047, 30071, 30097, 30137, 30319, 30469, 30493, 30497]

private theorem mid_page_20_exact :
    (nearBinaryPrimeIndexRange 30000 500).filter avoidsMidCatalogs = midPage20 := by
  have hSlice : midExcluded.filter (midPrimeInterval 30000 500) =
      [30011, 30013, 30029, 30059, 30089, 30091, 30103, 30109, 30113, 30133, 30139, 30161, 30169, 30181,
   30187, 30197, 30203, 30211, 30241, 30253, 30259, 30269, 30271, 30293, 30307, 30313, 30323, 30347,
   30367, 30403, 30427, 30431, 30467, 30491, 30119, 30223, 30341, 30389, 30391, 30449] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage21 : List ℕ :=
  [30593, 30643, 30661, 30713, 30773, 30859, 30881, 30911, 30931, 30971, 30977]

private theorem mid_page_21_exact :
    (nearBinaryPrimeIndexRange 30500 500).filter avoidsMidCatalogs = midPage21 := by
  have hSlice : midExcluded.filter (midPrimeInterval 30500 500) =
      [30509, 30517, 30529, 30539, 30553, 30557, 30559, 30577, 30631, 30649, 30671, 30689, 30697, 30707,
   30727, 30757, 30763, 30809, 30817, 30829, 30841, 30851, 30853, 30869, 30871, 30893, 30937, 30941,
   30949, 30983, 30637, 30677, 30703, 30781, 30803, 30839] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage22 : List ℕ :=
  [31063, 31079, 31153, 31159, 31193, 31231, 31267, 31321, 31327, 31337, 31391, 31393, 31469]

private theorem mid_page_22_exact :
    (nearBinaryPrimeIndexRange 31000 500).filter avoidsMidCatalogs = midPage22 := by
  have hSlice : midExcluded.filter (midPrimeInterval 31000 500) =
      [31013, 31033, 31051, 31069, 31081, 31091, 31123, 31139, 31147, 31151, 31181, 31183, 31189, 31219,
   31223, 31237, 31249, 31271, 31277, 31333, 31357, 31379, 31387, 31397, 31481, 31489, 31019, 31039,
   31121, 31177, 31247, 31253, 31259, 31307, 31319, 31477] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage23 : List ℕ :=
  [31511, 31513, 31573, 31601, 31607, 31627, 31667, 31721, 31729, 31799]

private theorem mid_page_23_exact :
    (nearBinaryPrimeIndexRange 31500 500).filter avoidsMidCatalogs = midPage23 := by
  have hSlice : midExcluded.filter (midPrimeInterval 31500 500) =
      [31517, 31531, 31543, 31547, 31567, 31583, 31649, 31657, 31663, 31687, 31699, 31727, 31741, 31751,
   31769, 31771, 31793, 31817, 31847, 31849, 31859, 31873, 31883, 31891, 31907, 31957, 31963, 31541,
   31643, 31723, 31973, 31981, 31991] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage24 : List ℕ :=
  [32003, 32029, 32057, 32063, 32089, 32141, 32191, 32251, 32303, 32359, 32363, 32423, 32467, 32497]

private theorem mid_page_24_exact :
    (nearBinaryPrimeIndexRange 32000 500).filter avoidsMidCatalogs = midPage24 := by
  have hSlice : midExcluded.filter (midPrimeInterval 32000 500) =
      [32009, 32027, 32051, 32059, 32069, 32083, 32099, 32117, 32119, 32143, 32159, 32173, 32183, 32189,
   32203, 32213, 32233, 32237, 32257, 32297, 32299, 32321, 32323, 32327, 32353, 32369, 32377, 32381,
   32401, 32411, 32413, 32429, 32441, 32479, 32491, 32077, 32261, 32309, 32341, 32371, 32443] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

def midWindowPart04 : List ℕ :=
  midPage20 ++ (midPage21 ++ (midPage22 ++ (midPage23 ++ midPage24)))

theorem mid_window_part_04_exact :
    (nearBinaryPrimeIndexRange 30000 2500).filter avoidsMidCatalogs = midWindowPart04 := by
  unfold midWindowPart04
  have hTail3 : (nearBinaryPrimeIndexRange 31500 1000).filter avoidsMidCatalogs =
      midPage23 ++ midPage24 :=
    mid_filtered_range_join (start := 31500) (left := 500) (right := 500)
      (middle := 32000) (length := 1000) rfl rfl mid_page_23_exact mid_page_24_exact
  have hTail2 : (nearBinaryPrimeIndexRange 31000 1500).filter avoidsMidCatalogs =
      midPage22 ++ (midPage23 ++ midPage24) :=
    mid_filtered_range_join (start := 31000) (left := 500) (right := 1000)
      (middle := 31500) (length := 1500) rfl rfl mid_page_22_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 30500 2000).filter avoidsMidCatalogs =
      midPage21 ++ (midPage22 ++ (midPage23 ++ midPage24)) :=
    mid_filtered_range_join (start := 30500) (left := 500) (right := 1500)
      (middle := 31000) (length := 2000) rfl rfl mid_page_21_exact hTail2
  exact mid_filtered_range_join (start := 30000) (left := 500) (right := 2000)
      (middle := 30500) (length := 2500) rfl rfl mid_page_20_exact hTail1

#print axioms mid_window_part_04_exact

end OMA.Erdos1052Z11NineSophieMidWindowCatalog
