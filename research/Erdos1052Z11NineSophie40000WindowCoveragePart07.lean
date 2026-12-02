import Erdos1052Z11NineSophie40000WindowCatalogData

namespace OMA.Erdos1052Z11NineSophie40000WindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def windowPage35 : List ℕ :=
  [57503, 57557, 57679, 57751, 57793, 57847, 57923, 57943, 57991]

private theorem window_page_35_exact :
    (nearBinaryPrimeIndexRange 57500 500).filter avoids40000Catalogs = windowPage35 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 57500 500) =
      [57527, 57529, 57559, 57571, 57587, 57593, 57601, 57637, 57641, 57649, 57653, 57667, 57689,
       57697, 57709, 57713, 57719, 57727, 57731, 57737, 57781, 57787, 57791, 57803, 57809, 57829,
       57839, 57853, 57859, 57881, 57899, 57901, 57917, 57947, 57973, 57977, 57773] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage36 : List ℕ :=
  [58049, 58109, 58111, 58151, 58153, 58193, 58199, 58229, 58237, 58313, 58393]

private theorem window_page_36_exact :
    (nearBinaryPrimeIndexRange 58000 500).filter avoids40000Catalogs = windowPage36 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 58000 500) =
      [58013, 58027, 58043, 58061, 58067, 58073, 58129, 58147, 58171, 58207, 58217, 58231, 58243,
       58271, 58309, 58321, 58337, 58363, 58367, 58369, 58379, 58391, 58403, 58417, 58427, 58439,
       58453, 58481, 58031, 58057, 58099, 58169, 58189, 58211, 58411, 58441, 58451, 58477] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage37 : List ℕ :=
  [58567, 58603, 58631, 58679, 58733, 58757, 58997]

private theorem window_page_37_exact :
    (nearBinaryPrimeIndexRange 58500 500).filter avoids40000Catalogs = windowPage37 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 58500 500) =
      [58511, 58537, 58543, 58549, 58573, 58579, 58601, 58613, 58657, 58661, 58687, 58693, 58699,
       58711, 58727, 58741, 58763, 58771, 58787, 58831, 58889, 58901, 58907, 58913, 58921, 58943,
       58963, 58967, 58979, 58991, 58789, 58897, 58909, 58937] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage38 : List ℕ :=
  [59009, 59029, 59113, 59123, 59149, 59207, 59221, 59273, 59333, 59359, 59387, 59393, 59407,
   59417, 59443, 59453, 59467, 59473]

private theorem window_page_38_exact :
    (nearBinaryPrimeIndexRange 59000 500).filter avoids40000Catalogs = windowPage38 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 59000 500) =
      [59023, 59051, 59063, 59069, 59077, 59083, 59093, 59107, 59119, 59141, 59159, 59167, 59183,
       59197, 59209, 59219, 59233, 59239, 59243, 59263, 59341, 59351, 59357, 59369, 59377, 59399,
       59419, 59441, 59447, 59497, 59011, 59021, 59053, 59281, 59471] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage39 : List ℕ :=
  [59581, 59629, 59651, 59723, 59753, 59771, 59779, 59797, 59921, 59951, 59981]

private theorem window_page_39_exact :
    (nearBinaryPrimeIndexRange 59500 500).filter avoids40000Catalogs = windowPage39 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 59500 500) =
      [59509, 59513, 59539, 59557, 59561, 59567, 59617, 59621, 59627, 59659, 59663, 59693, 59699,
       59707, 59729, 59743, 59747, 59791, 59809, 59833, 59863, 59879, 59887, 59929, 59957, 59999,
       59611, 59669, 59671, 59971] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

def window40000Part07 : List ℕ :=
  windowPage35 ++ (windowPage36 ++ (windowPage37 ++ (windowPage38 ++ windowPage39)))

theorem window_40000_part_07_exact :
    (nearBinaryPrimeIndexRange 57500 2500).filter avoids40000Catalogs = window40000Part07 := by
  unfold window40000Part07
  have hTail3 : (nearBinaryPrimeIndexRange 59000 1000).filter avoids40000Catalogs =
      windowPage38 ++ windowPage39 :=
    window40000_filtered_range_join (start := 59000) (left := 500) (right := 500)
      (middle := 59500) (length := 1000) rfl rfl window_page_38_exact window_page_39_exact
  have hTail2 : (nearBinaryPrimeIndexRange 58500 1500).filter avoids40000Catalogs =
      windowPage37 ++ (windowPage38 ++ windowPage39) :=
    window40000_filtered_range_join (start := 58500) (left := 500) (right := 1000)
      (middle := 59000) (length := 1500) rfl rfl window_page_37_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 58000 2000).filter avoids40000Catalogs =
      windowPage36 ++ (windowPage37 ++ (windowPage38 ++ windowPage39)) :=
    window40000_filtered_range_join (start := 58000) (left := 500) (right := 1500)
      (middle := 58500) (length := 2000) rfl rfl window_page_36_exact hTail2
  exact window40000_filtered_range_join (start := 57500) (left := 500) (right := 2000)
      (middle := 58000) (length := 2500) rfl rfl window_page_35_exact hTail1

#print axioms window_40000_part_07_exact

end OMA.Erdos1052Z11NineSophie40000WindowCatalog
