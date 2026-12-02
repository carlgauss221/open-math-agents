import Erdos1052Z11NineSophieMidWindowCatalogData

namespace OMA.Erdos1052Z11NineSophieMidWindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private def midPage30 : List ℕ :=
  [35023, 35069, 35111, 35149, 35171, 35221, 35323, 35381, 35393, 35423]

private theorem mid_page_30_exact :
    (nearBinaryPrimeIndexRange 35000 500).filter avoidsMidCatalogs = midPage30 := by
  have hSlice : midExcluded.filter (midPrimeInterval 35000 500) =
      [35051, 35053, 35059, 35081, 35083, 35089, 35099, 35107, 35117, 35129, 35153, 35159, 35201, 35227,
   35251, 35257, 35267, 35279, 35291, 35311, 35317, 35327, 35339, 35353, 35401, 35407, 35419, 35437,
   35447, 35449, 35491, 35027, 35141, 35281, 35363, 35461] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage31 : List ℕ :=
  [35531, 35533, 35573, 35591, 35603, 35753, 35771, 35797, 35879, 35911]

private theorem mid_page_31_exact :
    (nearBinaryPrimeIndexRange 35500 500).filter avoidsMidCatalogs = midPage31 := by
  have hSlice : midExcluded.filter (midPrimeInterval 35500 500) =
      [35507, 35527, 35543, 35569, 35593, 35597, 35617, 35677, 35729, 35731, 35747, 35759, 35801, 35831,
   35837, 35839, 35851, 35863, 35869, 35897, 35899, 35923, 35951, 35969, 35977, 35983, 35993, 35999,
   35509, 35521, 35537, 35671, 35803, 35809, 35933, 35963] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage32 : List ℕ :=
  [36011, 36013, 36097, 36109, 36137, 36191, 36217, 36263, 36293, 36307, 36353, 36451, 36493]

private theorem mid_page_32_exact :
    (nearBinaryPrimeIndexRange 36000 500).filter avoidsMidCatalogs = midPage32 := by
  have hSlice : midExcluded.filter (midPrimeInterval 36000 500) =
      [36007, 36017, 36037, 36061, 36067, 36073, 36083, 36131, 36151, 36187, 36209, 36229, 36241, 36251,
   36277, 36299, 36313, 36319, 36341, 36343, 36383, 36389, 36433, 36457, 36467, 36469, 36473, 36497,
   36107, 36161, 36269, 36373, 36479] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage33 : List ℕ :=
  [36527, 36551, 36563, 36607, 36637, 36653, 36677, 36691, 36781, 36791, 36793, 36857, 36871, 36887,
   36899, 36919, 36931, 36979, 36997]

private theorem mid_page_33_exact :
    (nearBinaryPrimeIndexRange 36500 500).filter avoidsMidCatalogs = midPage33 := by
  have hSlice : midExcluded.filter (midPrimeInterval 36500 500) =
      [36523, 36529, 36541, 36559, 36571, 36587, 36599, 36629, 36643, 36671, 36683, 36697, 36709, 36739,
   36749, 36767, 36779, 36787, 36809, 36877, 36901, 36913, 36923, 36929, 36943, 36947, 36973, 36583,
   36713, 36721, 36761, 36821, 36833, 36847] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

private def midPage34 : List ℕ :=
  [37013, 37049, 37097, 37159, 37217, 37243, 37253, 37309, 37337, 37369, 37379, 37397, 37463, 37489]

private theorem mid_page_34_exact :
    (nearBinaryPrimeIndexRange 37000 500).filter avoidsMidCatalogs = midPage34 := by
  have hSlice : midExcluded.filter (midPrimeInterval 37000 500) =
      [37003, 37019, 37021, 37039, 37057, 37061, 37117, 37123, 37139, 37171, 37181, 37189, 37199, 37201,
   37223, 37273, 37277, 37307, 37313, 37321, 37357, 37363, 37447, 37483, 37087, 37339, 37361, 37409,
   37423, 37441, 37493] := by decide +kernel
  exact (mid_filter_with_local_catalog hSlice).trans (by decide +kernel)

def midWindowPart06 : List ℕ :=
  midPage30 ++ (midPage31 ++ (midPage32 ++ (midPage33 ++ midPage34)))

theorem mid_window_part_06_exact :
    (nearBinaryPrimeIndexRange 35000 2500).filter avoidsMidCatalogs = midWindowPart06 := by
  unfold midWindowPart06
  have hTail3 : (nearBinaryPrimeIndexRange 36500 1000).filter avoidsMidCatalogs =
      midPage33 ++ midPage34 :=
    mid_filtered_range_join (start := 36500) (left := 500) (right := 500)
      (middle := 37000) (length := 1000) rfl rfl mid_page_33_exact mid_page_34_exact
  have hTail2 : (nearBinaryPrimeIndexRange 36000 1500).filter avoidsMidCatalogs =
      midPage32 ++ (midPage33 ++ midPage34) :=
    mid_filtered_range_join (start := 36000) (left := 500) (right := 1000)
      (middle := 36500) (length := 1500) rfl rfl mid_page_32_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 35500 2000).filter avoidsMidCatalogs =
      midPage31 ++ (midPage32 ++ (midPage33 ++ midPage34)) :=
    mid_filtered_range_join (start := 35500) (left := 500) (right := 1500)
      (middle := 36000) (length := 2000) rfl rfl mid_page_31_exact hTail2
  exact mid_filtered_range_join (start := 35000) (left := 500) (right := 2000)
      (middle := 35500) (length := 2500) rfl rfl mid_page_30_exact hTail1

#print axioms mid_window_part_06_exact

end OMA.Erdos1052Z11NineSophieMidWindowCatalog
