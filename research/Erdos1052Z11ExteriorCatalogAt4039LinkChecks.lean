import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart00
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart01
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart02
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart03
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart04
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart05
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart06
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart07
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart08
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart09
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart10
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart11
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart12
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart13
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart14
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart15
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart16
import Erdos1052Z11ExteriorCatalogAt4039LinkChecksPart17
import Erdos1052Z11ExteriorCatalogAt4039LinkSuffix

namespace OMA.Erdos1052Z11ExteriorCatalogAt4039

open OMA.Erdos1052Z11ExteriorCatalogAt4039Data (exteriorPrimeCatalog4039)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem exterior_link_4039_checked : exteriorPrimeCatalog4039.all exteriorLinkCheck4039 = true :=
  exterior_check_of_prefix_and_suffix (n := 3351) (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
    (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 0) (n := 1324) (m := 2027)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 0) (n := 425) (m := 899)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 0) (n := 175) (m := 250)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 0) (n := 77) (m := 98)
      exterior_link_part_00_4039_checked
      exterior_link_part_01_4039_checked)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 175) (n := 115) (m := 135)
      exterior_link_part_02_4039_checked
      exterior_link_part_03_4039_checked))
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 425) (n := 319) (m := 580)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 425) (n := 154) (m := 165)
      exterior_link_part_04_4039_checked
      exterior_link_part_05_4039_checked)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 744) (n := 180) (m := 400)
      exterior_link_part_06_4039_checked
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 924) (n := 192) (m := 208)
      exterior_link_part_07_4039_checked
      exterior_link_part_08_4039_checked))))
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 1324) (n := 910) (m := 1117)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 1324) (n := 442) (m := 468)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 1324) (n := 213) (m := 229)
      exterior_link_part_09_4039_checked
      exterior_link_part_10_4039_checked)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 1766) (n := 234) (m := 234)
      exterior_link_part_11_4039_checked
      exterior_link_part_12_4039_checked))
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 2234) (n := 493) (m := 624)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 2234) (n := 245) (m := 248)
      exterior_link_part_13_4039_checked
      exterior_link_part_14_4039_checked)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 2727) (n := 248) (m := 376)
      exterior_link_part_15_4039_checked
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4039) (check := exteriorLinkCheck4039)
      (i := 2975) (n := 248) (m := 128)
      exterior_link_part_16_4039_checked
      exterior_link_part_17_4039_checked)))))
    exterior_link_suffix_4039_checked

#print axioms exterior_link_4039_checked

end OMA.Erdos1052Z11ExteriorCatalogAt4039
