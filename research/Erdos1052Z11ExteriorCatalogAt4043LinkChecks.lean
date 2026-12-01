import Erdos1052Z11ExteriorCatalogAt4043LinkChecksPart0
import Erdos1052Z11ExteriorCatalogAt4043LinkChecksPart1
import Erdos1052Z11ExteriorCatalogAt4043LinkChecksPart2
import Erdos1052Z11ExteriorCatalogAt4043LinkChecksPart3
import Erdos1052Z11ExteriorCatalogAt4043LinkChecksPart4
import Erdos1052Z11ExteriorCatalogAt4043LinkChecksPart5
import Erdos1052Z11ExteriorCatalogAt4043LinkChecksPart6
import Erdos1052Z11ExteriorCatalogAt4043LinkChecksPart7

namespace OMA.Erdos1052Z11ExteriorCatalogAt4043

open OMA.Erdos1052Z11ExteriorCatalogAt4043Data (exteriorPrimeCatalog4043)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private theorem join_link_slices {i n m : ℕ}
    (hLeft : exteriorLinkSlice4043 i n = true) (hRight : exteriorLinkSlice4043 (i + n) m = true) :
    exteriorLinkSlice4043 i (n + m) = true := by
  unfold exteriorLinkSlice4043 at *
  simp only [List.take_add, List.all_append, List.drop_drop, hLeft, hRight, Bool.and_self]

private theorem all_links_of_full_slice {n : ℕ} (hLen : exteriorPrimeCatalog4043.length = n)
    (hCheck : exteriorLinkSlice4043 0 n = true) :
    exteriorPrimeCatalog4043.all exteriorLinkCheck4043 = true := by
  simpa only [exteriorLinkSlice4043, List.drop_zero, ← hLen, List.take_length] using hCheck

theorem exterior_link_4043_checked : exteriorPrimeCatalog4043.all exteriorLinkCheck4043 = true :=
  all_links_of_full_slice (n := 2014) (by decide +kernel)
    (join_link_slices (i := 0) (n := 1024) (m := 990)
      (join_link_slices (i := 0) (n := 512) (m := 512)
      (join_link_slices (i := 0) (n := 256) (m := 256)
      exterior_link_part_0_4043_checked
      exterior_link_part_1_4043_checked)
      (join_link_slices (i := 512) (n := 256) (m := 256)
      exterior_link_part_2_4043_checked
      exterior_link_part_3_4043_checked))
      (join_link_slices (i := 1024) (n := 512) (m := 478)
      (join_link_slices (i := 1024) (n := 256) (m := 256)
      exterior_link_part_4_4043_checked
      exterior_link_part_5_4043_checked)
      (join_link_slices (i := 1536) (n := 256) (m := 222)
      exterior_link_part_6_4043_checked
      exterior_link_part_7_4043_checked)))

#print axioms exterior_link_4043_checked

end OMA.Erdos1052Z11ExteriorCatalogAt4043
