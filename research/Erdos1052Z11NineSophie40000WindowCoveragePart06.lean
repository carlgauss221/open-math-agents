import Erdos1052Z11NineSophie40000WindowCatalogData

namespace OMA.Erdos1052Z11NineSophie40000WindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def windowPage30 : List ℕ :=
  [55057, 55201, 55207, 55217, 55249, 55339, 55351, 55381, 55487]

private theorem window_page_30_exact :
    (nearBinaryPrimeIndexRange 55000 500).filter avoids40000Catalogs = windowPage30 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 55000 500) =
      [55001, 55009, 55021, 55049, 55051, 55061, 55073, 55079, 55103, 55117, 55127, 55147, 55163,
       55171, 55213, 55219, 55229, 55243, 55259, 55313, 55331, 55333, 55337, 55343, 55373, 55399,
       55411, 55439, 55441, 55457, 55469, 55109, 55291] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage31 : List ℕ :=
  [55501, 55511, 55529, 55547, 55589, 55603, 55619, 55681, 55691, 55711, 55799, 55901, 55933,
   55949, 55967]

private theorem window_page_31_exact :
    (nearBinaryPrimeIndexRange 55500 500).filter avoids40000Catalogs = windowPage31 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 55500 500) =
      [55541, 55579, 55609, 55621, 55631, 55633, 55639, 55661, 55663, 55667, 55673, 55697, 55717,
       55721, 55733, 55763, 55793, 55807, 55813, 55819, 55823, 55829, 55837, 55843, 55849, 55889,
       55897, 55903, 55927, 55931, 55997, 55787, 55817, 55871, 55921, 55987] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage32 : List ℕ :=
  [56087, 56093, 56101, 56131, 56149, 56171, 56299, 56359, 56431, 56489]

private theorem window_page_32_exact :
    (nearBinaryPrimeIndexRange 56000 500).filter avoids40000Catalogs = windowPage32 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 56000 500) =
      [56003, 56009, 56039, 56041, 56053, 56099, 56123, 56167, 56179, 56197, 56207, 56209, 56237,
       56239, 56249, 56263, 56267, 56269, 56311, 56333, 56377, 56383, 56393, 56417, 56437, 56443,
       56453, 56467, 56473, 56479, 56081, 56113, 56369, 56401, 56477] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage33 : List ℕ :=
  [56501, 56519, 56543, 56681, 56711, 56713, 56779, 56809, 56821, 56843, 56857, 56893, 56957,
   56963, 56983]

private theorem window_page_33_exact :
    (nearBinaryPrimeIndexRange 56500 500).filter avoids40000Catalogs = windowPage33 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 56500 500) =
      [56503, 56509, 56527, 56531, 56533, 56569, 56591, 56597, 56599, 56611, 56629, 56633, 56659,
       56663, 56671, 56687, 56701, 56731, 56737, 56747, 56767, 56773, 56807, 56813, 56873, 56891,
       56897, 56909, 56923, 56929, 56941, 56989, 56999, 56783, 56827, 56911, 56921, 56951, 56993] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage34 : List ℕ :=
  [57059, 57073, 57097, 57131, 57149, 57223, 57241, 57269, 57271, 57287, 57329, 57331, 57373, 57467]

private theorem window_page_34_exact :
    (nearBinaryPrimeIndexRange 57000 500).filter avoids40000Catalogs = windowPage34 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 57000 500) =
      [57041, 57047, 57077, 57089, 57107, 57119, 57143, 57163, 57173, 57191, 57193, 57203, 57221,
       57251, 57259, 57283, 57301, 57347, 57367, 57389, 57397, 57413, 57427, 57457, 57487, 57493,
       57037, 57139, 57179, 57349, 57383] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

def window40000Part06 : List ℕ :=
  windowPage30 ++ (windowPage31 ++ (windowPage32 ++ (windowPage33 ++ windowPage34)))

theorem window_40000_part_06_exact :
    (nearBinaryPrimeIndexRange 55000 2500).filter avoids40000Catalogs = window40000Part06 := by
  unfold window40000Part06
  have hTail3 : (nearBinaryPrimeIndexRange 56500 1000).filter avoids40000Catalogs =
      windowPage33 ++ windowPage34 :=
    window40000_filtered_range_join (start := 56500) (left := 500) (right := 500)
      (middle := 57000) (length := 1000) rfl rfl window_page_33_exact window_page_34_exact
  have hTail2 : (nearBinaryPrimeIndexRange 56000 1500).filter avoids40000Catalogs =
      windowPage32 ++ (windowPage33 ++ windowPage34) :=
    window40000_filtered_range_join (start := 56000) (left := 500) (right := 1000)
      (middle := 56500) (length := 1500) rfl rfl window_page_32_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 55500 2000).filter avoids40000Catalogs =
      windowPage31 ++ (windowPage32 ++ (windowPage33 ++ windowPage34)) :=
    window40000_filtered_range_join (start := 55500) (left := 500) (right := 1500)
      (middle := 56000) (length := 2000) rfl rfl window_page_31_exact hTail2
  exact window40000_filtered_range_join (start := 55000) (left := 500) (right := 2000)
      (middle := 55500) (length := 2500) rfl rfl window_page_30_exact hTail1

#print axioms window_40000_part_06_exact

end OMA.Erdos1052Z11NineSophie40000WindowCatalog
