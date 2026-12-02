import Erdos1052Z11NineSophie40000WindowCatalogData

namespace OMA.Erdos1052Z11NineSophie40000WindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def windowPage25 : List ℕ :=
  [52501, 52517, 52583, 52673, 52709, 52721, 52733, 52747, 52769, 52919, 52967]

private theorem window_page_25_exact :
    (nearBinaryPrimeIndexRange 52500 500).filter avoids40000Catalogs = windowPage25 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 52500 500) =
      [52511, 52529, 52543, 52561, 52567, 52571, 52579, 52609, 52631, 52639, 52667, 52691, 52711,
       52727, 52757, 52807, 52813, 52817, 52837, 52859, 52861, 52879, 52883, 52889, 52901, 52903,
       52973, 52981, 52999, 52541, 52553, 52627, 52697, 52783, 52937, 52951, 52957, 52963] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage26 : List ℕ :=
  [53047, 53087, 53147, 53161, 53231, 53269, 53327, 53419]

private theorem window_page_26_exact :
    (nearBinaryPrimeIndexRange 53000 500).filter avoids40000Catalogs = windowPage26 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 53000 500) =
      [53003, 53017, 53051, 53069, 53077, 53093, 53101, 53113, 53117, 53129, 53149, 53173, 53189,
       53197, 53201, 53239, 53279, 53281, 53299, 53309, 53323, 53353, 53359, 53377, 53381, 53411,
       53437, 53441, 53453, 53479, 53089, 53171, 53233, 53267, 53401, 53407] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage27 : List ℕ :=
  [53503, 53609, 53633, 53653, 53693, 53731, 53783, 53861, 53887, 53897, 53951]

private theorem window_page_27_exact :
    (nearBinaryPrimeIndexRange 53500 500).filter avoids40000Catalogs = windowPage27 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 53500 500) =
      [53507, 53527, 53549, 53551, 53569, 53591, 53593, 53611, 53617, 53623, 53629, 53639, 53657,
       53681, 53719, 53777, 53791, 53813, 53819, 53831, 53849, 53857, 53881, 53917, 53923, 53927,
       53939, 53959, 53987, 53993, 53597, 53699, 53717, 53759, 53773, 53891, 53899] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage28 : List ℕ :=
  [54013, 54091, 54101, 54193, 54251, 54371, 54401, 54403, 54409, 54413, 54419, 54437, 54469, 54493]

private theorem window_page_28_exact :
    (nearBinaryPrimeIndexRange 54000 500).filter avoids40000Catalogs = windowPage28 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 54000 500) =
      [54001, 54011, 54037, 54059, 54083, 54133, 54139, 54151, 54163, 54167, 54181, 54269, 54287,
       54293, 54311, 54319, 54323, 54331, 54361, 54421, 54449, 54497, 54499, 54049, 54121, 54217,
       54277, 54347, 54367, 54377, 54443] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage29 : List ℕ :=
  [54541, 54563, 54631, 54721, 54773, 54829, 54851, 54917, 54983]

private theorem window_page_29_exact :
    (nearBinaryPrimeIndexRange 54500 500).filter avoids40000Catalogs = windowPage29 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 54500 500) =
      [54503, 54517, 54547, 54559, 54581, 54583, 54601, 54617, 54623, 54629, 54647, 54667, 54673,
       54679, 54709, 54713, 54751, 54767, 54779, 54787, 54799, 54833, 54869, 54877, 54881, 54907,
       54919, 54949, 54973, 54979, 54521, 54539, 54577, 54727, 54941, 54959] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

def window40000Part05 : List ℕ :=
  windowPage25 ++ (windowPage26 ++ (windowPage27 ++ (windowPage28 ++ windowPage29)))

theorem window_40000_part_05_exact :
    (nearBinaryPrimeIndexRange 52500 2500).filter avoids40000Catalogs = window40000Part05 := by
  unfold window40000Part05
  have hTail3 : (nearBinaryPrimeIndexRange 54000 1000).filter avoids40000Catalogs =
      windowPage28 ++ windowPage29 :=
    window40000_filtered_range_join (start := 54000) (left := 500) (right := 500)
      (middle := 54500) (length := 1000) rfl rfl window_page_28_exact window_page_29_exact
  have hTail2 : (nearBinaryPrimeIndexRange 53500 1500).filter avoids40000Catalogs =
      windowPage27 ++ (windowPage28 ++ windowPage29) :=
    window40000_filtered_range_join (start := 53500) (left := 500) (right := 1000)
      (middle := 54000) (length := 1500) rfl rfl window_page_27_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 53000 2000).filter avoids40000Catalogs =
      windowPage26 ++ (windowPage27 ++ (windowPage28 ++ windowPage29)) :=
    window40000_filtered_range_join (start := 53000) (left := 500) (right := 1500)
      (middle := 53500) (length := 2000) rfl rfl window_page_26_exact hTail2
  exact window40000_filtered_range_join (start := 52500) (left := 500) (right := 2000)
      (middle := 53000) (length := 2500) rfl rfl window_page_25_exact hTail1

#print axioms window_40000_part_05_exact

end OMA.Erdos1052Z11NineSophie40000WindowCatalog
