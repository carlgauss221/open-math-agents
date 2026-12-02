import Erdos1052Z11NineSophieMidWindowCatalogData

namespace OMA.Erdos1052Z11NineSophieMidWindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private def midPage25 : List ℕ :=
  [32533, 32561, 32603, 32611, 32713, 32797, 32843, 32933, 32957, 32987]

private theorem mid_page_25_exact :
    (nearBinaryPrimeIndexRange 32500 500).filter avoidsMidCatalogs = midPage25 := by
  have hSlice : midExcluded.filter (midPrimeInterval 32500 500) =
      [32503, 32531, 32563, 32569, 32573, 32579, 32587, 32609, 32621, 32633, 32647, 32653, 32687, 32693,
   32707, 32717, 32771, 32779, 32789, 32803, 32831, 32833, 32839, 32869, 32887, 32909, 32911, 32917,
   32939, 32941, 32969, 32971, 32983, 32993, 32999, 32507, 32537, 32719, 32749, 32783, 32801] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage26 : List ℕ :=
  [33013, 33049, 33071, 33161, 33329, 33391, 33457]

private theorem mid_page_26_exact :
    (nearBinaryPrimeIndexRange 33000 500).filter avoidsMidCatalogs = midPage26 := by
  have hSlice : midExcluded.filter (midPrimeInterval 33000 500) =
      [33029, 33037, 33053, 33073, 33107, 33113, 33119, 33151, 33179, 33181, 33199, 33211, 33223, 33247,
   33287, 33289, 33301, 33311, 33343, 33347, 33353, 33377, 33403, 33409, 33427, 33461, 33469, 33479,
   33487, 33493, 33023, 33083, 33091, 33149, 33191, 33203, 33317, 33331, 33349, 33359, 33413] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage27 : List ℕ :=
  [33529, 33547, 33587, 33599, 33601, 33613, 33623, 33637, 33641, 33739, 33751, 33791, 33827, 33851,
   33889, 33923, 33937, 33941]

private theorem mid_page_27_exact :
    (nearBinaryPrimeIndexRange 33500 500).filter avoidsMidCatalogs = midPage27 := by
  have hSlice : midExcluded.filter (midPrimeInterval 33500 500) =
      [33503, 33521, 33533, 33563, 33569, 33581, 33589, 33617, 33619, 33629, 33721, 33757, 33767, 33769,
   33773, 33797, 33809, 33829, 33857, 33863, 33871, 33893, 33911, 33967, 33997, 33577, 33647, 33679,
   33703, 33713, 33749, 33811, 33931, 33961] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage28 : List ℕ :=
  [34019, 34031, 34123, 34127, 34157, 34159, 34171, 34231, 34267, 34273, 34429]

private theorem mid_page_28_exact :
    (nearBinaryPrimeIndexRange 34000 500).filter avoidsMidCatalogs = midPage28 := by
  have hSlice : midExcluded.filter (midPrimeInterval 34000 500) =
      [34033, 34039, 34057, 34061, 34129, 34141, 34147, 34183, 34211, 34213, 34217, 34259, 34261, 34283,
   34297, 34301, 34303, 34313, 34319, 34327, 34337, 34351, 34367, 34369, 34403, 34421, 34439, 34457,
   34469, 34471, 34483, 34487, 34499, 34253, 34361, 34381] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage29 : List ℕ :=
  [34511, 34589, 34631, 34651, 34739, 34757, 34759, 34763, 34807, 34819, 34883, 34939, 34961]

private theorem mid_page_29_exact :
    (nearBinaryPrimeIndexRange 34500 500).filter avoidsMidCatalogs = midPage29 := by
  have hSlice : midExcluded.filter (midPrimeInterval 34500 500) =
      [34501, 34513, 34519, 34537, 34543, 34549, 34603, 34607, 34613, 34649, 34667, 34673, 34679, 34687,
   34693, 34721, 34729, 34781, 34841, 34843, 34847, 34849, 34871, 34897, 34913, 34919, 34949, 34963,
   34981, 34583, 34591, 34703, 34747, 34877] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

def midWindowPart05 : List ℕ :=
  midPage25 ++ (midPage26 ++ (midPage27 ++ (midPage28 ++ midPage29)))

theorem mid_window_part_05_exact :
    (nearBinaryPrimeIndexRange 32500 2500).filter avoidsMidCatalogs = midWindowPart05 := by
  unfold midWindowPart05
  have hTail3 : (nearBinaryPrimeIndexRange 34000 1000).filter avoidsMidCatalogs =
      midPage28 ++ midPage29 :=
    mid_filtered_range_join (start := 34000) (left := 500) (right := 500)
      (middle := 34500) (length := 1000) rfl rfl mid_page_28_exact mid_page_29_exact
  have hTail2 : (nearBinaryPrimeIndexRange 33500 1500).filter avoidsMidCatalogs =
      midPage27 ++ (midPage28 ++ midPage29) :=
    mid_filtered_range_join (start := 33500) (left := 500) (right := 1000)
      (middle := 34000) (length := 1500) rfl rfl mid_page_27_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 33000 2000).filter avoidsMidCatalogs =
      midPage26 ++ (midPage27 ++ (midPage28 ++ midPage29)) :=
    mid_filtered_range_join (start := 33000) (left := 500) (right := 1500)
      (middle := 33500) (length := 2000) rfl rfl mid_page_26_exact hTail2
  exact mid_filtered_range_join (start := 32500) (left := 500) (right := 2000)
      (middle := 33000) (length := 2500) rfl rfl mid_page_25_exact hTail1

#print axioms mid_window_part_05_exact

end OMA.Erdos1052Z11NineSophieMidWindowCatalog
