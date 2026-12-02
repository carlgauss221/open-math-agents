import Erdos1052Z11NineSophieMidWindowCatalogData

namespace OMA.Erdos1052Z11NineSophieMidWindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private def midPage35 : List ℕ :=
  [37619, 37693, 37799, 37811, 37831, 37847, 37853, 37861, 37951, 37957, 37987, 37993, 37997]

private theorem mid_page_35_exact :
    (nearBinaryPrimeIndexRange 37500 500).filter avoidsMidCatalogs = midPage35 := by
  have hSlice : midExcluded.filter (midPrimeInterval 37500 500) =
      [37501, 37507, 37511, 37517, 37529, 37537, 37547, 37549, 37561, 37571, 37573, 37579, 37589, 37591,
   37607, 37633, 37643, 37649, 37657, 37663, 37691, 37699, 37717, 37747, 37781, 37783, 37813, 37871,
   37879, 37889, 37907, 37963, 37967, 37991, 37567, 37897] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage36 : List ℕ :=
  [38201, 38261, 38333, 38371, 38393, 38449, 38461]

private theorem mid_page_36_exact :
    (nearBinaryPrimeIndexRange 38000 500).filter avoidsMidCatalogs = midPage36 := by
  have hSlice : midExcluded.filter (midPrimeInterval 38000 500) =
      [38011, 38047, 38053, 38113, 38119, 38149, 38167, 38177, 38183, 38189, 38197, 38219, 38231, 38237,
   38239, 38273, 38281, 38287, 38299, 38303, 38317, 38327, 38329, 38351, 38377, 38431, 38459, 38039,
   38069, 38083, 38153, 38321, 38447, 38453] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage37 : List ℕ :=
  [38629, 38699, 38723, 38737, 38867, 38921, 38933, 38953, 38971, 38977, 38993]

private theorem mid_page_37_exact :
    (nearBinaryPrimeIndexRange 38500 500).filter avoidsMidCatalogs = midPage37 := by
  have hSlice : midExcluded.filter (midPrimeInterval 38500 500) =
      [38501, 38543, 38557, 38561, 38567, 38569, 38593, 38603, 38609, 38611, 38651, 38653, 38669, 38671,
   38677, 38729, 38747, 38749, 38767, 38783, 38791, 38803, 38833, 38851, 38861, 38873, 38891, 38917,
   38923, 38959, 38639, 38693, 38707, 38711, 38713, 38821, 38839, 38903] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage38 : List ℕ :=
  [39019, 39023, 39047, 39097, 39163, 39191, 39227, 39229, 39239, 39241, 39317, 39323, 39371, 39383,
   39419, 39461, 39499]

private theorem mid_page_38_exact :
    (nearBinaryPrimeIndexRange 39000 500).filter avoidsMidCatalogs = midPage38 := by
  have hSlice : midExcluded.filter (midPrimeInterval 39000 500) =
      [39041, 39043, 39079, 39089, 39103, 39107, 39113, 39119, 39133, 39139, 39157, 39161, 39181, 39199,
   39209, 39217, 39251, 39293, 39313, 39343, 39367, 39373, 39397, 39409, 39443, 39233, 39301, 39341,
   39359, 39439, 39451] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage39 : List ℕ :=
  [39509, 39511, 39667, 39671, 39679, 39761, 39791, 39827, 39829, 39869, 39883, 39979]

private theorem mid_page_39_exact :
    (nearBinaryPrimeIndexRange 39500 500).filter avoidsMidCatalogs = midPage39 := by
  have hSlice : midExcluded.filter (midPrimeInterval 39500 500) =
      [39503, 39521, 39541, 39551, 39563, 39569, 39581, 39607, 39619, 39623, 39631, 39659, 39703, 39709,
   39727, 39733, 39749, 39769, 39779, 39839, 39841, 39847, 39857, 39863, 39887, 39901, 39929, 39953,
   39971, 39983, 39989, 39719, 39799, 39821, 39877, 39937] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

def midWindowPart07 : List ℕ :=
  midPage35 ++ (midPage36 ++ (midPage37 ++ (midPage38 ++ midPage39)))

theorem mid_window_part_07_exact :
    (nearBinaryPrimeIndexRange 37500 2500).filter avoidsMidCatalogs = midWindowPart07 := by
  unfold midWindowPart07
  have hTail3 : (nearBinaryPrimeIndexRange 39000 1000).filter avoidsMidCatalogs =
      midPage38 ++ midPage39 :=
    mid_filtered_range_join (start := 39000) (left := 500) (right := 500)
      (middle := 39500) (length := 1000) rfl rfl mid_page_38_exact mid_page_39_exact
  have hTail2 : (nearBinaryPrimeIndexRange 38500 1500).filter avoidsMidCatalogs =
      midPage37 ++ (midPage38 ++ midPage39) :=
    mid_filtered_range_join (start := 38500) (left := 500) (right := 1000)
      (middle := 39000) (length := 1500) rfl rfl mid_page_37_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 38000 2000).filter avoidsMidCatalogs =
      midPage36 ++ (midPage37 ++ (midPage38 ++ midPage39)) :=
    mid_filtered_range_join (start := 38000) (left := 500) (right := 1500)
      (middle := 38500) (length := 2000) rfl rfl mid_page_36_exact hTail2
  exact mid_filtered_range_join (start := 37500) (left := 500) (right := 2000)
      (middle := 38000) (length := 2500) rfl rfl mid_page_35_exact hTail1

#print axioms mid_window_part_07_exact

end OMA.Erdos1052Z11NineSophieMidWindowCatalog
