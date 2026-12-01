import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart00
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart01
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart02
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart03
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart04
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart05
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart06
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart07
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart08
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart09
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart10
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart11
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart12
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart13
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart14
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart15
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart16
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart17
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart18
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart19
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart20
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart21
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart22
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart23
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart24
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart25
import Erdos1052Z11ExteriorCatalogAt4037LinkChecksPart26
import Erdos1052Z11ExteriorCatalogAt4037LinkSuffix

namespace OMA.Erdos1052Z11ExteriorCatalogAt4037

open OMA.Erdos1052Z11ExteriorCatalogAt4037Data (exteriorPrimeCatalog4037)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem exterior_link_4037_checked : exteriorPrimeCatalog4037.all exteriorLinkCheck4037 = true :=
  exterior_check_of_prefix_and_suffix (n := 4332) (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
    (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 0) (n := 1609) (m := 2723)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 0) (n := 552) (m := 1057)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 0) (n := 223) (m := 329)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 0) (n := 62) (m := 161)
      exterior_link_part_00_4037_checked
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 62) (n := 75) (m := 86)
      exterior_link_part_01_4037_checked
      exterior_link_part_02_4037_checked))
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 223) (n := 98) (m := 231)
      exterior_link_part_03_4037_checked
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 321) (n := 110) (m := 121)
      exterior_link_part_04_4037_checked
      exterior_link_part_05_4037_checked)))
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 552) (n := 409) (m := 648)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 552) (n := 128) (m := 281)
      exterior_link_part_06_4037_checked
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 680) (n := 138) (m := 143)
      exterior_link_part_07_4037_checked
      exterior_link_part_08_4037_checked))
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 961) (n := 309) (m := 339)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 961) (n := 151) (m := 158)
      exterior_link_part_09_4037_checked
      exterior_link_part_10_4037_checked)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 1270) (n := 164) (m := 175)
      exterior_link_part_11_4037_checked
      exterior_link_part_12_4037_checked))))
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 1609) (n := 1328) (m := 1395)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 1609) (n := 544) (m := 784)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 1609) (n := 179) (m := 365)
      exterior_link_part_13_4037_checked
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 1788) (n := 179) (m := 186)
      exterior_link_part_14_4037_checked
      exterior_link_part_15_4037_checked))
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 2153) (n := 392) (m := 392)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 2153) (n := 196) (m := 196)
      exterior_link_part_16_4037_checked
      exterior_link_part_17_4037_checked)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 2545) (n := 196) (m := 196)
      exterior_link_part_18_4037_checked
      exterior_link_part_19_4037_checked)))
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 2937) (n := 611) (m := 784)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 2937) (n := 199) (m := 412)
      exterior_link_part_20_4037_checked
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 3136) (n := 206) (m := 206)
      exterior_link_part_21_4037_checked
      exterior_link_part_22_4037_checked))
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 3548) (n := 412) (m := 372)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 3548) (n := 206) (m := 206)
      exterior_link_part_23_4037_checked
      exterior_link_part_24_4037_checked)
      (join_exterior_check_slices (xs := exteriorPrimeCatalog4037) (check := exteriorLinkCheck4037)
      (i := 3960) (n := 206) (m := 166)
      exterior_link_part_25_4037_checked
      exterior_link_part_26_4037_checked)))))
    exterior_link_suffix_4037_checked

#print axioms exterior_link_4037_checked

end OMA.Erdos1052Z11ExteriorCatalogAt4037
