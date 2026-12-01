import Erdos1052Z11ExteriorCatalogAt4039BaseChecksPart00
import Erdos1052Z11ExteriorCatalogAt4039BaseChecksPart01
import Erdos1052Z11ExteriorCatalogAt4039BaseChecksPart02
import Erdos1052Z11ExteriorCatalogAt4039BaseChecksPart03

namespace OMA.Erdos1052Z11ExteriorCatalogAt4039

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem exterior_base_4039_checked : farTwoFreeMultiplierList.all exteriorBaseCheck4039 = true :=
  exterior_check_of_prefix_and_suffix (n := 150) (xs := farTwoFreeMultiplierList) (check := exteriorBaseCheck4039)
    (join_exterior_check_slices (xs := farTwoFreeMultiplierList) (check := exteriorBaseCheck4039)
      (i := 0) (n := 15) (m := 135)
      (join_exterior_check_slices (xs := farTwoFreeMultiplierList) (check := exteriorBaseCheck4039)
      (i := 0) (n := 5) (m := 10)
      exterior_base_part_00_4039_checked
      exterior_base_part_01_4039_checked)
      (join_exterior_check_slices (xs := farTwoFreeMultiplierList) (check := exteriorBaseCheck4039)
      (i := 15) (n := 44) (m := 91)
      exterior_base_part_02_4039_checked
      exterior_base_part_03_4039_checked))
    (by decide +kernel)

#print axioms exterior_base_4039_checked

end OMA.Erdos1052Z11ExteriorCatalogAt4039
