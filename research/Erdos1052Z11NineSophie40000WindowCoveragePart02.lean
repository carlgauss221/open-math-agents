import Erdos1052Z11NineSophie40000WindowCatalogData

namespace OMA.Erdos1052Z11NineSophie40000WindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def windowPage10 : List ℕ :=
  [45077, 45119, 45121, 45131, 45307, 45361]

private theorem window_page_10_exact :
    (nearBinaryPrimeIndexRange 45000 500).filter avoids40000Catalogs = windowPage10 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 45000 500) =
      [45007, 45013, 45053, 45083, 45127, 45137, 45139, 45161, 45179, 45181, 45197, 45233, 45247,
       45259, 45263, 45281, 45289, 45293, 45319, 45329, 45337, 45341, 45343, 45403, 45439, 45481,
       45491, 45497, 45061, 45191, 45317, 45377, 45389, 45413, 45427, 45433] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage11 : List ℕ :=
  [45557, 45589, 45737, 45751, 45817, 45821, 45833, 45853, 45863, 45953]

private theorem window_page_11_exact :
    (nearBinaryPrimeIndexRange 45500 500).filter avoids40000Catalogs = windowPage11 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 45500 500) =
      [45503, 45523, 45533, 45569, 45587, 45613, 45631, 45641, 45659, 45677, 45691, 45697, 45757,
       45763, 45767, 45779, 45827, 45869, 45887, 45893, 45949, 45959, 45971, 45979, 45989, 45541,
       45553, 45599, 45667, 45673, 45707, 45823, 45841, 45943] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage12 : List ℕ :=
  [46049, 46051, 46061, 46093, 46141, 46219, 46439, 46477, 46499]

private theorem window_page_12_exact :
    (nearBinaryPrimeIndexRange 46000 500).filter avoids40000Catalogs = windowPage12 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 46000 500) =
      [46021, 46027, 46073, 46091, 46103, 46147, 46153, 46171, 46183, 46187, 46199, 46229, 46237,
       46271, 46279, 46301, 46309, 46327, 46337, 46349, 46351, 46381, 46399, 46411, 46441, 46447,
       46451, 46457, 46489, 46099, 46133, 46181, 46261, 46273, 46307, 46471] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage13 : List ℕ :=
  [46523, 46559, 46591, 46633, 46649, 46811, 46997]

private theorem window_page_13_exact :
    (nearBinaryPrimeIndexRange 46500 500).filter avoids40000Catalogs = windowPage13 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 46500 500) =
      [46507, 46511, 46567, 46619, 46639, 46643, 46663, 46691, 46703, 46723, 46727, 46747, 46751,
       46769, 46771, 46807, 46817, 46819, 46831, 46853, 46861, 46867, 46877, 46889, 46901, 46919,
       46933, 46957, 46993, 46549, 46573, 46589, 46601, 46679, 46681, 46687, 46757, 46829] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage14 : List ℕ :=
  [47017, 47041, 47093, 47123, 47137, 47147, 47161, 47221, 47237, 47293, 47317, 47363, 47419, 47491]

private theorem window_page_14_exact :
    (nearBinaryPrimeIndexRange 47000 500).filter avoids40000Catalogs = windowPage14 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 47000 500) =
      [47051, 47057, 47059, 47087, 47111, 47119, 47129, 47143, 47149, 47189, 47251, 47279, 47287,
       47297, 47303, 47309, 47339, 47351, 47353, 47381, 47387, 47389, 47417, 47431, 47459, 47497,
       47207, 47269, 47407, 47441] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

def window40000Part02 : List ℕ :=
  windowPage10 ++ (windowPage11 ++ (windowPage12 ++ (windowPage13 ++ windowPage14)))

theorem window_40000_part_02_exact :
    (nearBinaryPrimeIndexRange 45000 2500).filter avoids40000Catalogs = window40000Part02 := by
  unfold window40000Part02
  have hTail3 : (nearBinaryPrimeIndexRange 46500 1000).filter avoids40000Catalogs =
      windowPage13 ++ windowPage14 :=
    window40000_filtered_range_join (start := 46500) (left := 500) (right := 500)
      (middle := 47000) (length := 1000) rfl rfl window_page_13_exact window_page_14_exact
  have hTail2 : (nearBinaryPrimeIndexRange 46000 1500).filter avoids40000Catalogs =
      windowPage12 ++ (windowPage13 ++ windowPage14) :=
    window40000_filtered_range_join (start := 46000) (left := 500) (right := 1000)
      (middle := 46500) (length := 1500) rfl rfl window_page_12_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 45500 2000).filter avoids40000Catalogs =
      windowPage11 ++ (windowPage12 ++ (windowPage13 ++ windowPage14)) :=
    window40000_filtered_range_join (start := 45500) (left := 500) (right := 1500)
      (middle := 46000) (length := 2000) rfl rfl window_page_11_exact hTail2
  exact window40000_filtered_range_join (start := 45000) (left := 500) (right := 2000)
      (middle := 45500) (length := 2500) rfl rfl window_page_10_exact hTail1

#print axioms window_40000_part_02_exact

end OMA.Erdos1052Z11NineSophie40000WindowCatalog
