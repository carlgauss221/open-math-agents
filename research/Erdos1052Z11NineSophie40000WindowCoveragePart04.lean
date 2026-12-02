import Erdos1052Z11NineSophie40000WindowCatalogData

namespace OMA.Erdos1052Z11NineSophie40000WindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def windowPage20 : List ℕ :=
  [50069, 50101, 50119, 50153, 50159, 50221, 50287, 50377, 50383, 50387, 50423, 50441, 50459, 50461]

private theorem window_page_20_exact :
    (nearBinaryPrimeIndexRange 50000 500).filter avoids40000Catalogs = windowPage20 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 50000 500) =
      [50023, 50033, 50047, 50051, 50053, 50077, 50093, 50129, 50147, 50177, 50227, 50231, 50261,
       50273, 50291, 50311, 50321, 50341, 50359, 50363, 50411, 50417, 50497, 50021, 50087, 50111,
       50123, 50131, 50207, 50263, 50329, 50333] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage21 : List ℕ :=
  [50539, 50599, 50723, 50767, 50777, 50867, 50873, 50893, 50993]

private theorem window_page_21_exact :
    (nearBinaryPrimeIndexRange 50500 500).filter avoids40000Catalogs = windowPage21 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 50500 500) =
      [50503, 50513, 50527, 50543, 50581, 50591, 50593, 50647, 50651, 50671, 50683, 50707, 50741,
       50773, 50789, 50821, 50849, 50857, 50891, 50909, 50951, 50957, 50969, 50971, 50989, 50549,
       50551, 50587, 50627, 50753, 50833, 50839, 50923, 50929] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage22 : List ℕ :=
  [51137, 51157, 51197, 51203, 51217, 51239, 51257, 51341, 51413, 51427, 51437, 51439, 51449]

private theorem window_page_22_exact :
    (nearBinaryPrimeIndexRange 51000 500).filter avoids40000Catalogs = windowPage22 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 51000 500) =
      [51031, 51043, 51059, 51071, 51109, 51131, 51133, 51193, 51199, 51229, 51241, 51283, 51287,
       51307, 51329, 51343, 51349, 51361, 51383, 51407, 51419, 51431, 51461, 51479, 51481, 51487,
       51001, 51047, 51061, 51151, 51169, 51263, 51347, 51421, 51473] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage23 : List ℕ :=
  [51577, 51581, 51607, 51613, 51803, 51827, 51859, 51929]

private theorem window_page_23_exact :
    (nearBinaryPrimeIndexRange 51500 500).filter avoids40000Catalogs = windowPage23 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 51500 500) =
      [51503, 51511, 51517, 51521, 51539, 51551, 51563, 51599, 51631, 51637, 51659, 51679, 51691,
       51719, 51721, 51749, 51767, 51787, 51797, 51817, 51839, 51853, 51869, 51871, 51893, 51899,
       51907, 51913, 51949, 51971, 51973, 51977, 51991, 51593, 51647, 51673, 51683, 51713, 51769,
       51829, 51941] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def windowPage24 : List ℕ :=
  [52021, 52067, 52103, 52153, 52181, 52201, 52291, 52301, 52321, 52361, 52363, 52379]

private theorem window_page_24_exact :
    (nearBinaryPrimeIndexRange 52000 500).filter avoids40000Catalogs = windowPage24 := by
  have hSlice : window40000Excluded.filter (window40000PrimeInterval 52000 500) =
      [52009, 52027, 52051, 52057, 52069, 52081, 52121, 52147, 52163, 52177, 52223, 52237, 52249,
       52253, 52259, 52267, 52369, 52387, 52391, 52433, 52453, 52457, 52489, 52127, 52183, 52189,
       52289, 52313] := by decide +kernel
  exact (window40000_filter_with_local_catalog hSlice).trans (by decide +kernel)

def window40000Part04 : List ℕ :=
  windowPage20 ++ (windowPage21 ++ (windowPage22 ++ (windowPage23 ++ windowPage24)))

theorem window_40000_part_04_exact :
    (nearBinaryPrimeIndexRange 50000 2500).filter avoids40000Catalogs = window40000Part04 := by
  unfold window40000Part04
  have hTail3 : (nearBinaryPrimeIndexRange 51500 1000).filter avoids40000Catalogs =
      windowPage23 ++ windowPage24 :=
    window40000_filtered_range_join (start := 51500) (left := 500) (right := 500)
      (middle := 52000) (length := 1000) rfl rfl window_page_23_exact window_page_24_exact
  have hTail2 : (nearBinaryPrimeIndexRange 51000 1500).filter avoids40000Catalogs =
      windowPage22 ++ (windowPage23 ++ windowPage24) :=
    window40000_filtered_range_join (start := 51000) (left := 500) (right := 1000)
      (middle := 51500) (length := 1500) rfl rfl window_page_22_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 50500 2000).filter avoids40000Catalogs =
      windowPage21 ++ (windowPage22 ++ (windowPage23 ++ windowPage24)) :=
    window40000_filtered_range_join (start := 50500) (left := 500) (right := 1500)
      (middle := 51000) (length := 2000) rfl rfl window_page_21_exact hTail2
  exact window40000_filtered_range_join (start := 50000) (left := 500) (right := 2000)
      (middle := 50500) (length := 2500) rfl rfl window_page_20_exact hTail1

#print axioms window_40000_part_04_exact

end OMA.Erdos1052Z11NineSophie40000WindowCatalog
