import Erdos1052Z11NineSophieMidWindowCatalogData

namespace OMA.Erdos1052Z11NineSophieMidWindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private def midPage15 : List ℕ :=
  [27527, 27529, 27541, 27647, 27673, 27689, 27847]

private theorem mid_page_15_exact :
    (nearBinaryPrimeIndexRange 27500 500).filter avoidsMidCatalogs = midPage15 := by
  have hSlice : midExcluded.filter (midPrimeInterval 27500 500) =
      [27581, 27583, 27611, 27617, 27631, 27653, 27697, 27701, 27733, 27737, 27739, 27751, 27763, 27767,
   27773, 27779, 27791, 27799, 27803, 27817, 27823, 27851, 27883, 27893, 27901, 27917, 27919, 27943,
   27953, 27961, 27967, 27983, 27997, 27509, 27539, 27551, 27691, 27743, 27749, 27793, 27809, 27827,
   27941, 27947] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage16 : List ℕ :=
  [28109, 28111, 28201, 28283, 28351, 28387]

private theorem mid_page_16_exact :
    (nearBinaryPrimeIndexRange 28000 500).filter avoidsMidCatalogs = midPage16 := by
  have hSlice : midExcluded.filter (midPrimeInterval 28000 500) =
      [28001, 28027, 28051, 28057, 28069, 28081, 28087, 28097, 28099, 28123, 28151, 28163, 28183, 28211,
   28219, 28229, 28277, 28279, 28289, 28297, 28307, 28309, 28319, 28349, 28393, 28403, 28409, 28411,
   28429, 28433, 28439, 28447, 28463, 28477, 28493, 28499, 28019, 28031, 28181] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage17 : List ℕ :=
  [28517, 28547, 28579, 28607, 28627, 28649, 28711, 28771, 28789, 28793, 28817, 28837, 28843, 28901,
   28921, 28949, 28961]

private theorem mid_page_17_exact :
    (nearBinaryPrimeIndexRange 28500 500).filter avoidsMidCatalogs = midPage17 := by
  have hSlice : midExcluded.filter (midPrimeInterval 28500 500) =
      [28513, 28537, 28549, 28559, 28571, 28573, 28591, 28603, 28619, 28621, 28631, 28643, 28657, 28661,
   28663, 28669, 28687, 28697, 28703, 28723, 28729, 28751, 28753, 28759, 28807, 28813, 28859, 28867,
   28871, 28879, 28909, 28927, 28933, 28979, 28541, 28597] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage18 : List ℕ :=
  [29027, 29129, 29147, 29153, 29179, 29209, 29333, 29383, 29387]

private theorem mid_page_18_exact :
    (nearBinaryPrimeIndexRange 29000 500).filter avoidsMidCatalogs = midPage18 := by
  have hSlice : midExcluded.filter (midPrimeInterval 29000 500) =
      [29009, 29017, 29021, 29033, 29059, 29063, 29077, 29101, 29123, 29137, 29167, 29191, 29201, 29207,
   29221, 29231, 29243, 29251, 29269, 29287, 29297, 29303, 29311, 29339, 29347, 29363, 29389, 29411,
   29423, 29437, 29443, 29473, 29483, 29023, 29131, 29173, 29327, 29399, 29401, 29429, 29453] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage19 : List ℕ :=
  [29663, 29671, 29921, 29983]

private theorem mid_page_19_exact :
    (nearBinaryPrimeIndexRange 29500 500).filter avoidsMidCatalogs = midPage19 := by
  have hSlice : midExcluded.filter (midPrimeInterval 29500 500) =
      [29501, 29527, 29531, 29537, 29569, 29573, 29581, 29587, 29599, 29629, 29633, 29641, 29669, 29683,
   29717, 29723, 29741, 29753, 29759, 29803, 29819, 29833, 29837, 29851, 29863, 29873, 29879, 29881,
   29927, 29947, 29959, 29989, 29567, 29611, 29761, 29789, 29867, 29917] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

def midWindowPart03 : List ℕ :=
  midPage15 ++ (midPage16 ++ (midPage17 ++ (midPage18 ++ midPage19)))

theorem mid_window_part_03_exact :
    (nearBinaryPrimeIndexRange 27500 2500).filter avoidsMidCatalogs = midWindowPart03 := by
  unfold midWindowPart03
  have hTail3 : (nearBinaryPrimeIndexRange 29000 1000).filter avoidsMidCatalogs =
      midPage18 ++ midPage19 :=
    mid_filtered_range_join (start := 29000) (left := 500) (right := 500)
      (middle := 29500) (length := 1000) rfl rfl mid_page_18_exact mid_page_19_exact
  have hTail2 : (nearBinaryPrimeIndexRange 28500 1500).filter avoidsMidCatalogs =
      midPage17 ++ (midPage18 ++ midPage19) :=
    mid_filtered_range_join (start := 28500) (left := 500) (right := 1000)
      (middle := 29000) (length := 1500) rfl rfl mid_page_17_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 28000 2000).filter avoidsMidCatalogs =
      midPage16 ++ (midPage17 ++ (midPage18 ++ midPage19)) :=
    mid_filtered_range_join (start := 28000) (left := 500) (right := 1500)
      (middle := 28500) (length := 2000) rfl rfl mid_page_16_exact hTail2
  exact mid_filtered_range_join (start := 27500) (left := 500) (right := 2000)
      (middle := 28000) (length := 2500) rfl rfl mid_page_15_exact hTail1

#print axioms mid_window_part_03_exact

end OMA.Erdos1052Z11NineSophieMidWindowCatalog
