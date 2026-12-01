import Erdos1052Z11ExteriorCatalogAt4041LinkChecksPart00
import Erdos1052Z11ExteriorCatalogAt4041LinkChecksPart01
import Erdos1052Z11ExteriorCatalogAt4041LinkChecksPart02
import Erdos1052Z11ExteriorCatalogAt4041LinkChecksPart03
import Erdos1052Z11ExteriorCatalogAt4041LinkChecksPart04
import Erdos1052Z11ExteriorCatalogAt4041LinkChecksPart05
import Erdos1052Z11ExteriorCatalogAt4041LinkChecksPart06
import Erdos1052Z11ExteriorCatalogAt4041LinkChecksPart07
import Erdos1052Z11ExteriorCatalogAt4041LinkChecksPart08
import Erdos1052Z11ExteriorCatalogAt4041LinkChecksPart09
import Erdos1052Z11ExteriorCatalogAt4041LinkChecksPart10
import Erdos1052Z11ExteriorCatalogAt4041LinkChecksPart11
import Erdos1052Z11ExteriorCatalogAt4041LinkChecksPart12
import Erdos1052Z11ExteriorCatalogAt4041LinkSuffix

namespace OMA.Erdos1052Z11ExteriorCatalogAt4041

open OMA.Erdos1052Z11ExteriorCatalogAt4041Data
  (exteriorPrimeCatalog4041)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private theorem join_link_slices {i n m : ℕ}
    (hLeft : exteriorLinkSlice4041 i n = true) (hRight : exteriorLinkSlice4041 (i + n) m = true) :
    exteriorLinkSlice4041 i (n + m) = true := by
  unfold exteriorLinkSlice4041 at *
  simp only [List.take_add, List.all_append, List.drop_drop, hLeft, hRight, Bool.and_self]

private theorem all_links_of_prefix_and_suffix {n : ℕ}
    (hPrefix : exteriorLinkSlice4041 0 n = true)
    (hSuffix : (exteriorPrimeCatalog4041.drop n).all exteriorLinkCheck4041 = true) :
    exteriorPrimeCatalog4041.all exteriorLinkCheck4041 = true := by
  have hHead : (exteriorPrimeCatalog4041.take n).all exteriorLinkCheck4041 = true := by
    simpa only [exteriorLinkSlice4041, List.drop_zero] using hPrefix
  calc
    _ = ((exteriorPrimeCatalog4041.take n) ++ (exteriorPrimeCatalog4041.drop n)).all exteriorLinkCheck4041 := by
      rw [List.take_append_drop]
    _ = true := by simp only [List.all_append, hHead, hSuffix, Bool.and_self]

theorem exterior_link_4041_checked : exteriorPrimeCatalog4041.all exteriorLinkCheck4041 = true :=
  all_links_of_prefix_and_suffix (n := 3215)
    (join_link_slices (i := 0) (n := 1536) (m := 1679)
      (join_link_slices (i := 0) (n := 768) (m := 768)
      (join_link_slices (i := 0) (n := 256) (m := 512)
      exterior_link_part_00_4041_checked
      (join_link_slices (i := 256) (n := 256) (m := 256)
      exterior_link_part_01_4041_checked
      exterior_link_part_02_4041_checked))
      (join_link_slices (i := 768) (n := 256) (m := 512)
      exterior_link_part_03_4041_checked
      (join_link_slices (i := 1024) (n := 256) (m := 256)
      exterior_link_part_04_4041_checked
      exterior_link_part_05_4041_checked)))
      (join_link_slices (i := 1536) (n := 768) (m := 911)
      (join_link_slices (i := 1536) (n := 256) (m := 512)
      exterior_link_part_06_4041_checked
      (join_link_slices (i := 1792) (n := 256) (m := 256)
      exterior_link_part_07_4041_checked
      exterior_link_part_08_4041_checked))
      (join_link_slices (i := 2304) (n := 512) (m := 399)
      (join_link_slices (i := 2304) (n := 256) (m := 256)
      exterior_link_part_09_4041_checked
      exterior_link_part_10_4041_checked)
      (join_link_slices (i := 2816) (n := 256) (m := 143)
      exterior_link_part_11_4041_checked
      exterior_link_part_12_4041_checked))))
    exterior_link_suffix_4041_checked

#print axioms exterior_link_4041_checked

end OMA.Erdos1052Z11ExteriorCatalogAt4041
