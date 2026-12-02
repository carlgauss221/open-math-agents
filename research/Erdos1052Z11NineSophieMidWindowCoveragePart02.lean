import Erdos1052Z11NineSophieMidWindowCatalogData

namespace OMA.Erdos1052Z11NineSophieMidWindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private def midPage10 : List ℕ :=
  [25031, 25097, 25121, 25219, 25243, 25307, 25309, 25343, 25349, 25367, 25391, 25453]

private theorem mid_page_10_exact :
    (nearBinaryPrimeIndexRange 25000 500).filter avoidsMidCatalogs = midPage10 := by
  have hSlice : midExcluded.filter (midPrimeInterval 25000 500) =
      [25013, 25033, 25037, 25057, 25073, 25087, 25111, 25117, 25153, 25163, 25183, 25189, 25229, 25253,
   25261, 25339, 25357, 25373, 25409, 25411, 25423, 25439, 25447, 25457, 25469, 25471, 25127, 25147,
   25169, 25171, 25237, 25247, 25301, 25303, 25321, 25463] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage11 : List ℕ :=
  [25603, 25621, 25657, 25717, 25741, 25747, 25793, 25841, 25873, 25919, 25933]

private theorem mid_page_11_exact :
    (nearBinaryPrimeIndexRange 25500 500).filter avoidsMidCatalogs = midPage11 := by
  have hSlice : midExcluded.filter (midPrimeInterval 25500 500) =
      [25523, 25537, 25541, 25561, 25577, 25579, 25583, 25589, 25601, 25609, 25633, 25643, 25667, 25673,
   25679, 25693, 25703, 25733, 25759, 25771, 25799, 25819, 25847, 25849, 25889, 25903, 25913, 25931,
   25939, 25943, 25951, 25981, 25997, 25999, 25639, 25763, 25801, 25867, 25969] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage12 : List ℕ :=
  [26041, 26113, 26141, 26177, 26183, 26203, 26209, 26267, 26387, 26407, 26431, 26489]

private theorem mid_page_12_exact :
    (nearBinaryPrimeIndexRange 26000 500).filter avoidsMidCatalogs = midPage12 := by
  have hSlice : midExcluded.filter (midPrimeInterval 26000 500) =
      [26003, 26017, 26021, 26029, 26053, 26099, 26111, 26119, 26153, 26161, 26171, 26189, 26237, 26251,
   26263, 26293, 26309, 26317, 26321, 26339, 26347, 26357, 26371, 26393, 26399, 26417, 26423, 26437,
   26449, 26459, 26497, 26083, 26107, 26227, 26249, 26261, 26297, 26479] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage13 : List ℕ :=
  [26539, 26573, 26597, 26627, 26759, 26783, 26801, 26879, 26921]

private theorem mid_page_13_exact :
    (nearBinaryPrimeIndexRange 26500 500).filter avoidsMidCatalogs = midPage13 := by
  have hSlice : midExcluded.filter (midPrimeInterval 26500 500) =
      [26501, 26513, 26557, 26561, 26633, 26641, 26647, 26681, 26693, 26701, 26711, 26713, 26717, 26723,
   26729, 26737, 26777, 26813, 26821, 26839, 26849, 26861, 26863, 26881, 26891, 26893, 26903, 26927,
   26951, 26959, 26981, 26987, 26591, 26669, 26683, 26687, 26699, 26731, 26833, 26947, 26953, 26993] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage14 : List ℕ :=
  [27011, 27017, 27059, 27067, 27271, 27281, 27361, 27409, 27449]

private theorem mid_page_14_exact :
    (nearBinaryPrimeIndexRange 27000 500).filter avoidsMidCatalogs = midPage14 := by
  have hSlice : midExcluded.filter (midPrimeInterval 27000 500) =
      [27031, 27043, 27061, 27073, 27077, 27091, 27103, 27107, 27109, 27127, 27143, 27179, 27191, 27197,
   27211, 27239, 27241, 27253, 27259, 27283, 27329, 27367, 27397, 27427, 27431, 27437, 27457, 27479,
   27481, 27277, 27299, 27337, 27407, 27487] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

def midWindowPart02 : List ℕ :=
  midPage10 ++ (midPage11 ++ (midPage12 ++ (midPage13 ++ midPage14)))

theorem mid_window_part_02_exact :
    (nearBinaryPrimeIndexRange 25000 2500).filter avoidsMidCatalogs = midWindowPart02 := by
  unfold midWindowPart02
  have hTail3 : (nearBinaryPrimeIndexRange 26500 1000).filter avoidsMidCatalogs =
      midPage13 ++ midPage14 :=
    mid_filtered_range_join (start := 26500) (left := 500) (right := 500)
      (middle := 27000) (length := 1000) rfl rfl mid_page_13_exact mid_page_14_exact
  have hTail2 : (nearBinaryPrimeIndexRange 26000 1500).filter avoidsMidCatalogs =
      midPage12 ++ (midPage13 ++ midPage14) :=
    mid_filtered_range_join (start := 26000) (left := 500) (right := 1000)
      (middle := 26500) (length := 1500) rfl rfl mid_page_12_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 25500 2000).filter avoidsMidCatalogs =
      midPage11 ++ (midPage12 ++ (midPage13 ++ midPage14)) :=
    mid_filtered_range_join (start := 25500) (left := 500) (right := 1500)
      (middle := 26000) (length := 2000) rfl rfl mid_page_11_exact hTail2
  exact mid_filtered_range_join (start := 25000) (left := 500) (right := 2000)
      (middle := 25500) (length := 2500) rfl rfl mid_page_10_exact hTail1

#print axioms mid_window_part_02_exact

end OMA.Erdos1052Z11NineSophieMidWindowCatalog
