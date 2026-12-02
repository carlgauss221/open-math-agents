import Erdos1052Z11NineSophie40000WindowCatalogData

namespace OMA.Erdos1052Z11NineSophie40000WindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def windowPage05 : List ℕ :=
  [42643, 42649, 42677, 42683, 42719, 42839]

private theorem window_page_05_exact :
    (nearBinaryPrimeIndexRange 42500 500).filter avoids40000Catalogs = windowPage05 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 42500 500) =
      [42533, 42557, 42569, 42571, 42577, 42611, 42667, 42689, 42697, 42701, 42703, 42709, 42727,
       42737, 42743, 42751, 42787, 42797, 42821, 42829, 42841, 42853, 42859, 42863, 42899, 42901,
       42929, 42937, 42943, 42953, 42967, 42979, 42989, 42509, 42589, 42641, 42767, 42773, 42793,
       42923, 42961] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage06 : List ℕ :=
  [43003, 43103, 43117, 43151, 43201, 43291, 43331, 43457, 43487]

private theorem window_page_06_exact :
    (nearBinaryPrimeIndexRange 43000 500).filter avoids40000Catalogs = windowPage06 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 43000 500) =
      [43013, 43019, 43049, 43051, 43067, 43093, 43133, 43159, 43177, 43189, 43207, 43223, 43237,
       43261, 43271, 43313, 43319, 43321, 43391, 43397, 43399, 43403, 43411, 43427, 43441, 43451,
       43481, 43499, 43037, 43063, 43283] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage07 : List ℕ :=
  [43651, 43661, 43783, 43867]

private theorem window_page_07_exact :
    (nearBinaryPrimeIndexRange 43500 500).filter avoids40000Catalogs = windowPage07 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 43500 500) =
      [43517, 43541, 43543, 43577, 43591, 43597, 43607, 43609, 43613, 43627, 43633, 43649, 43669,
       43691, 43721, 43753, 43759, 43777, 43781, 43787, 43789, 43853, 43889, 43891, 43913, 43933,
       43943, 43951, 43961, 43963, 43969, 43973, 43987, 43991, 43997, 43573, 43579, 43711, 43717,
       43793, 43801] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage08 : List ℕ :=
  [44041, 44071, 44131, 44257, 44279, 44357, 44453, 44483, 44497]

private theorem window_page_08_exact :
    (nearBinaryPrimeIndexRange 44000 500).filter avoids40000Catalogs = windowPage08 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 44000 500) =
      [44017, 44021, 44027, 44029, 44053, 44059, 44087, 44089, 44111, 44123, 44129, 44171, 44179,
       44201, 44203, 44207, 44221, 44249, 44263, 44267, 44269, 44281, 44293, 44351, 44371, 44381,
       44383, 44389, 44449, 44491, 44101, 44119, 44159, 44189, 44273, 44417] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage09 : List ℕ :=
  [44501, 44507, 44579, 44621, 44623, 44711, 44789, 44819, 44867, 44879, 44909, 44983, 44987]

private theorem window_page_09_exact :
    (nearBinaryPrimeIndexRange 44500 500).filter avoids40000Catalogs = windowPage09 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 44500 500) =
      [44531, 44533, 44537, 44543, 44587, 44617, 44633, 44647, 44651, 44687, 44699, 44701, 44729,
       44753, 44771, 44773, 44809, 44839, 44843, 44887, 44893, 44917, 44927, 44939, 44953, 44959,
       44971, 44519, 44549, 44563, 44641, 44657, 44683, 44741, 44777, 44797, 44851, 44963] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

def window40000Part01 : List ℕ :=
  windowPage05 ++ (windowPage06 ++ (windowPage07 ++ (windowPage08 ++ windowPage09)))

theorem window_40000_part_01_exact :
    (nearBinaryPrimeIndexRange 42500 2500).filter avoids40000Catalogs = window40000Part01 := by
  unfold window40000Part01
  have hTail3 : (nearBinaryPrimeIndexRange 44000 1000).filter avoids40000Catalogs =
      windowPage08 ++ windowPage09 :=
    window40000_filtered_range_join (start := 44000) (left := 500) (right := 500)
      (middle := 44500) (length := 1000) rfl rfl window_page_08_exact window_page_09_exact
  have hTail2 : (nearBinaryPrimeIndexRange 43500 1500).filter avoids40000Catalogs =
      windowPage07 ++ (windowPage08 ++ windowPage09) :=
    window40000_filtered_range_join (start := 43500) (left := 500) (right := 1000)
      (middle := 44000) (length := 1500) rfl rfl window_page_07_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 43000 2000).filter avoids40000Catalogs =
      windowPage06 ++ (windowPage07 ++ (windowPage08 ++ windowPage09)) :=
    window40000_filtered_range_join (start := 43000) (left := 500) (right := 1500)
      (middle := 43500) (length := 2000) rfl rfl window_page_06_exact hTail2
  exact window40000_filtered_range_join (start := 42500) (left := 500) (right := 2000)
      (middle := 43000) (length := 2500) rfl rfl window_page_05_exact hTail1

#print axioms window_40000_part_01_exact

end OMA.Erdos1052Z11NineSophie40000WindowCatalog
