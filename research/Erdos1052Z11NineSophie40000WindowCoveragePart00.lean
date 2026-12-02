import Erdos1052Z11NineSophie40000WindowCatalogData

namespace OMA.Erdos1052Z11NineSophie40000WindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def windowPage00 : List ℕ :=
  [40111, 40129, 40213, 40241, 40289, 40357, 40387, 40427, 40433, 40493]

private theorem window_page_00_exact :
    (nearBinaryPrimeIndexRange 40000 500).filter avoids40000Catalogs = windowPage00 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 40000 500) =
      [40009, 40013, 40031, 40037, 40039, 40063, 40087, 40093, 40099, 40123, 40127, 40151, 40153,
       40163, 40169, 40177, 40189, 40193, 40231, 40237, 40277, 40343, 40351, 40429, 40459, 40471,
       40483, 40487, 40499, 40253, 40283, 40361, 40423] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage01 : List ℕ :=
  [40507, 40531, 40559, 40577, 40591, 40609, 40637, 40751, 40763, 40771, 40847, 40883]

private theorem window_page_01_exact :
    (nearBinaryPrimeIndexRange 40500 500).filter avoids40000Catalogs = windowPage01 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 40500 500) =
      [40519, 40529, 40543, 40583, 40597, 40627, 40639, 40693, 40697, 40699, 40709, 40759, 40801,
       40823, 40841, 40849, 40853, 40867, 40879, 40897, 40903, 40927, 40933, 40949, 40961, 40973,
       40993, 40739, 40787, 40813, 40819, 40829, 40939] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage02 : List ℕ :=
  [41039, 41057, 41117, 41189, 41221, 41233, 41269, 41281, 41341, 41351, 41357, 41387, 41479]

private theorem window_page_02_exact :
    (nearBinaryPrimeIndexRange 41000 500).filter avoids40000Catalogs = windowPage02 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 41000 500) =
      [41011, 41017, 41023, 41047, 41051, 41077, 41081, 41141, 41143, 41149, 41161, 41179, 41183,
       41201, 41203, 41213, 41227, 41243, 41257, 41263, 41299, 41333, 41381, 41389, 41399, 41411,
       41413, 41443, 41453, 41467, 41113, 41131, 41177, 41231, 41491] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage03 : List ℕ :=
  [41519, 41687, 41761, 41771, 41777, 41813, 41851, 41887, 41893, 41903, 41947, 41959, 41981]

private theorem window_page_03_exact :
    (nearBinaryPrimeIndexRange 41500 500).filter avoids40000Catalogs = windowPage03 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 41500 500) =
      [41513, 41521, 41539, 41543, 41549, 41579, 41593, 41609, 41617, 41621, 41627, 41641, 41651,
       41659, 41669, 41681, 41719, 41737, 41759, 41801, 41809, 41843, 41849, 41863, 41879, 41897,
       41911, 41927, 41941, 41953, 41957, 41983, 41999, 41507, 41597, 41603, 41611, 41647, 41729,
       41969] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage04 : List ℕ :=
  [42043, 42101, 42139, 42181, 42197, 42209, 42239, 42257, 42283, 42307, 42331, 42349, 42379,
   42397, 42451, 42461, 42487, 42499]

private theorem window_page_04_exact :
    (nearBinaryPrimeIndexRange 42000 500).filter avoids40000Catalogs = windowPage04 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 42000 500) =
      [42013, 42019, 42061, 42071, 42073, 42083, 42131, 42157, 42169, 42179, 42187, 42193, 42221,
       42223, 42227, 42281, 42293, 42299, 42323, 42373, 42391, 42403, 42407, 42409, 42433, 42437,
       42443, 42463, 42473, 42491, 42017, 42023, 42089, 42337, 42359, 42457, 42467] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

def window40000Part00 : List ℕ :=
  windowPage00 ++ (windowPage01 ++ (windowPage02 ++ (windowPage03 ++ windowPage04)))

theorem window_40000_part_00_exact :
    (nearBinaryPrimeIndexRange 40000 2500).filter avoids40000Catalogs = window40000Part00 := by
  unfold window40000Part00
  have hTail3 : (nearBinaryPrimeIndexRange 41500 1000).filter avoids40000Catalogs =
      windowPage03 ++ windowPage04 :=
    window40000_filtered_range_join (start := 41500) (left := 500) (right := 500)
      (middle := 42000) (length := 1000) rfl rfl window_page_03_exact window_page_04_exact
  have hTail2 : (nearBinaryPrimeIndexRange 41000 1500).filter avoids40000Catalogs =
      windowPage02 ++ (windowPage03 ++ windowPage04) :=
    window40000_filtered_range_join (start := 41000) (left := 500) (right := 1000)
      (middle := 41500) (length := 1500) rfl rfl window_page_02_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 40500 2000).filter avoids40000Catalogs =
      windowPage01 ++ (windowPage02 ++ (windowPage03 ++ windowPage04)) :=
    window40000_filtered_range_join (start := 40500) (left := 500) (right := 1500)
      (middle := 41000) (length := 2000) rfl rfl window_page_01_exact hTail2
  exact window40000_filtered_range_join (start := 40000) (left := 500) (right := 2000)
      (middle := 40500) (length := 2500) rfl rfl window_page_00_exact hTail1

#print axioms window_40000_part_00_exact

end OMA.Erdos1052Z11NineSophie40000WindowCatalog
