import Erdos1052Z11NineSophieMidWindowCatalogData

namespace OMA.Erdos1052Z11NineSophieMidWindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private def midPage00 : List ℕ :=
  [20021, 20023, 20051, 20089, 20113, 20117, 20149, 20173, 20287, 20327, 20333, 20341, 20357, 20393]

private theorem mid_page_00_exact :
    (nearBinaryPrimeIndexRange 20000 500).filter avoidsMidCatalogs = midPage00 := by
  have hSlice : midExcluded.filter (midPrimeInterval 20000 500) =
      [20011, 20029, 20047, 20063, 20107, 20129, 20143, 20147, 20161, 20177, 20183, 20201, 20219, 20231,
   20233, 20249, 20261, 20269, 20297, 20323, 20347, 20359, 20369, 20399, 20407, 20411, 20441, 20443,
   20479, 20483, 20071, 20101, 20123, 20353, 20389, 20431, 20477] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage01 : List ℕ :=
  [20521, 20563, 20611, 20639, 20663, 20693, 20747, 20753, 20759, 20809, 20857, 20887]

private theorem mid_page_01_exact :
    (nearBinaryPrimeIndexRange 20500 500).filter avoidsMidCatalogs = midPage01 := by
  have hSlice : midExcluded.filter (midPrimeInterval 20500 500) =
      [20507, 20509, 20533, 20543, 20549, 20593, 20599, 20627, 20641, 20681, 20717, 20731, 20749, 20771,
   20773, 20789, 20807, 20879, 20897, 20899, 20903, 20921, 20929, 20939, 20947, 20959, 20981, 20983,
   20551, 20707, 20719, 20743, 20849, 20873, 20963] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage02 : List ℕ :=
  [21019, 21023, 21061, 21067, 21143, 21149, 21179, 21191, 21193, 21227, 21319, 21323, 21397, 21407,
   21481]

private theorem mid_page_02_exact :
    (nearBinaryPrimeIndexRange 21000 500).filter avoidsMidCatalogs = midPage02 := by
  have hSlice : midExcluded.filter (midPrimeInterval 21000 500) =
      [21001, 21011, 21013, 21017, 21031, 21059, 21089, 21101, 21107, 21121, 21139, 21157, 21163, 21211,
   21221, 21269, 21277, 21283, 21313, 21317, 21341, 21377, 21379, 21383, 21391, 21401, 21419, 21433,
   21467, 21487, 21491, 21169, 21187, 21247, 21347, 21493, 21499] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage03 : List ℕ :=
  [21563, 21577, 21601, 21617, 21647, 21683, 21713, 21727, 21739, 21751, 21767, 21773, 21799, 21817,
   21841, 21911, 21937, 21977, 21991]

private theorem mid_page_03_exact :
    (nearBinaryPrimeIndexRange 21500 500).filter avoidsMidCatalogs = midPage03 := by
  have hSlice : midExcluded.filter (midPrimeInterval 21500 500) =
      [21503, 21517, 21521, 21523, 21529, 21557, 21559, 21569, 21587, 21589, 21599, 21611, 21613, 21649,
   21661, 21673, 21701, 21737, 21787, 21803, 21821, 21839, 21851, 21859, 21863, 21871, 21893, 21929,
   21943, 21961, 21757, 21881, 21997] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage04 : List ℕ :=
  [22037, 22079, 22093, 22109, 22133, 22159, 22247, 22273, 22283, 22291, 22349, 22397, 22441, 22469,
   22483]

private theorem mid_page_04_exact :
    (nearBinaryPrimeIndexRange 22000 500).filter avoidsMidCatalogs = midPage04 := by
  have hSlice : midExcluded.filter (midPrimeInterval 22000 500) =
      [22027, 22031, 22039, 22063, 22067, 22091, 22111, 22123, 22129, 22147, 22157, 22189, 22193, 22229,
   22259, 22271, 22277, 22279, 22303, 22307, 22369, 22381, 22409, 22447, 22453, 22003, 22013, 22051,
   22073, 22153, 22171, 22343, 22367, 22391, 22433, 22481] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

def midWindowPart00 : List ℕ :=
  midPage00 ++ (midPage01 ++ (midPage02 ++ (midPage03 ++ midPage04)))

theorem mid_window_part_00_exact :
    (nearBinaryPrimeIndexRange 20000 2500).filter avoidsMidCatalogs = midWindowPart00 := by
  unfold midWindowPart00
  have hTail3 : (nearBinaryPrimeIndexRange 21500 1000).filter avoidsMidCatalogs =
      midPage03 ++ midPage04 :=
    mid_filtered_range_join (start := 21500) (left := 500) (right := 500)
      (middle := 22000) (length := 1000) rfl rfl mid_page_03_exact mid_page_04_exact
  have hTail2 : (nearBinaryPrimeIndexRange 21000 1500).filter avoidsMidCatalogs =
      midPage02 ++ (midPage03 ++ midPage04) :=
    mid_filtered_range_join (start := 21000) (left := 500) (right := 1000)
      (middle := 21500) (length := 1500) rfl rfl mid_page_02_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 20500 2000).filter avoidsMidCatalogs =
      midPage01 ++ (midPage02 ++ (midPage03 ++ midPage04)) :=
    mid_filtered_range_join (start := 20500) (left := 500) (right := 1500)
      (middle := 21000) (length := 2000) rfl rfl mid_page_01_exact hTail2
  exact mid_filtered_range_join (start := 20000) (left := 500) (right := 2000)
      (middle := 20500) (length := 2500) rfl rfl mid_page_00_exact hTail1

#print axioms mid_window_part_00_exact

end OMA.Erdos1052Z11NineSophieMidWindowCatalog
