import Erdos1052Z11NineSophie40000WindowCatalogData

namespace OMA.Erdos1052Z11NineSophie40000WindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def windowPage15 : List ℕ :=
  [47533, 47599, 47659, 47741, 47743, 47869]

private theorem window_page_15_exact :
    (nearBinaryPrimeIndexRange 47500 500).filter avoids40000Catalogs = windowPage15 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 47500 500) =
      [47501, 47507, 47521, 47527, 47543, 47563, 47569, 47581, 47629, 47653, 47657, 47681, 47699,
       47711, 47713, 47717, 47737, 47777, 47779, 47791, 47797, 47807, 47809, 47837, 47857, 47881,
       47903, 47911, 47917, 47939, 47947, 47951, 47963, 47969, 47977, 47981, 47513, 47591, 47609,
       47623, 47639, 47701, 47819, 47843, 47933] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage16 : List ℕ :=
  [48029, 48073, 48109, 48121, 48163, 48193, 48259, 48271]

private theorem window_page_16_exact :
    (nearBinaryPrimeIndexRange 48000 500).filter avoids40000Catalogs = windowPage16 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 48000 500) =
      [48017, 48023, 48079, 48091, 48119, 48131, 48157, 48179, 48187, 48221, 48281, 48311, 48313,
       48341, 48371, 48383, 48407, 48409, 48449, 48463, 48473, 48479, 48481, 48491, 48497, 48049,
       48197, 48239, 48247, 48299, 48337, 48353, 48397, 48413, 48437, 48487] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage17 : List ℕ :=
  [48541, 48563, 48677, 48751, 48767, 48869, 48883, 48991]

private theorem window_page_17_exact :
    (nearBinaryPrimeIndexRange 48500 500).filter avoids40000Catalogs = windowPage17 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 48500 500) =
      [48523, 48527, 48539, 48571, 48589, 48593, 48611, 48619, 48623, 48661, 48673, 48679, 48731,
       48733, 48757, 48761, 48779, 48781, 48787, 48799, 48809, 48817, 48821, 48823, 48847, 48857,
       48871, 48889, 48907, 48947, 48953, 48973, 48533, 48647, 48649, 48859, 48989] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage18 : List ℕ :=
  [49019, 49031, 49109, 49193, 49207, 49277, 49367, 49417, 49499]

private theorem window_page_18_exact :
    (nearBinaryPrimeIndexRange 49000 500).filter avoids40000Catalogs = windowPage18 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 49000 500) =
      [49003, 49033, 49037, 49057, 49069, 49081, 49103, 49117, 49121, 49123, 49139, 49157, 49169,
       49171, 49177, 49199, 49201, 49253, 49261, 49279, 49297, 49307, 49331, 49333, 49339, 49363,
       49369, 49391, 49393, 49409, 49411, 49429, 49451, 49459, 49477, 49481, 49009, 49043, 49211,
       49223, 49433, 49463] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage19 : List ℕ :=
  [49531, 49627, 49667, 49711, 49787, 49789, 49877, 49921, 49927, 49937, 49993]

private theorem window_page_19_exact :
    (nearBinaryPrimeIndexRange 49500 500).filter avoids40000Catalogs = windowPage19 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 49500 500) =
      [49523, 49537, 49547, 49549, 49559, 49597, 49603, 49613, 49633, 49639, 49663, 49669, 49681,
       49697, 49727, 49739, 49741, 49747, 49757, 49801, 49807, 49843, 49871, 49891, 49919, 49939,
       49943, 49957, 49991, 49529, 49783, 49811, 49823, 49831, 49853, 49999] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

def window40000Part03 : List ℕ :=
  windowPage15 ++ (windowPage16 ++ (windowPage17 ++ (windowPage18 ++ windowPage19)))

theorem window_40000_part_03_exact :
    (nearBinaryPrimeIndexRange 47500 2500).filter avoids40000Catalogs = window40000Part03 := by
  unfold window40000Part03
  have hTail3 : (nearBinaryPrimeIndexRange 49000 1000).filter avoids40000Catalogs =
      windowPage18 ++ windowPage19 :=
    window40000_filtered_range_join (start := 49000) (left := 500) (right := 500)
      (middle := 49500) (length := 1000) rfl rfl window_page_18_exact window_page_19_exact
  have hTail2 : (nearBinaryPrimeIndexRange 48500 1500).filter avoids40000Catalogs =
      windowPage17 ++ (windowPage18 ++ windowPage19) :=
    window40000_filtered_range_join (start := 48500) (left := 500) (right := 1000)
      (middle := 49000) (length := 1500) rfl rfl window_page_17_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 48000 2000).filter avoids40000Catalogs =
      windowPage16 ++ (windowPage17 ++ (windowPage18 ++ windowPage19)) :=
    window40000_filtered_range_join (start := 48000) (left := 500) (right := 1500)
      (middle := 48500) (length := 2000) rfl rfl window_page_16_exact hTail2
  exact window40000_filtered_range_join (start := 47500) (left := 500) (right := 2000)
      (middle := 48000) (length := 2500) rfl rfl window_page_15_exact hTail1

#print axioms window_40000_part_03_exact

end OMA.Erdos1052Z11NineSophie40000WindowCatalog
