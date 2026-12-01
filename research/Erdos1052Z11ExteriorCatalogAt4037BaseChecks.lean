import Erdos1052Z11ExteriorCatalogAt4037BaseChecksPart00
import Erdos1052Z11ExteriorCatalogAt4037BaseChecksPart01
import Erdos1052Z11ExteriorCatalogAt4037BaseChecksPart02
import Erdos1052Z11ExteriorCatalogAt4037BaseChecksPart03

namespace OMA.Erdos1052Z11ExteriorCatalogAt4037

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem exterior_base_4037_checked : farTwoFreeMultiplierList.all exteriorBaseCheck4037 = true :=
  exterior_check_of_prefix_and_suffix (n := 150) (xs := farTwoFreeMultiplierList) (check := exteriorBaseCheck4037)
    (join_exterior_check_slices (xs := farTwoFreeMultiplierList) (check := exteriorBaseCheck4037)
      (i := 0) (n := 11) (m := 139)
      (join_exterior_check_slices (xs := farTwoFreeMultiplierList) (check := exteriorBaseCheck4037)
      (i := 0) (n := 4) (m := 7)
      exterior_base_part_00_4037_checked
      exterior_base_part_01_4037_checked)
      (join_exterior_check_slices (xs := farTwoFreeMultiplierList) (check := exteriorBaseCheck4037)
      (i := 11) (n := 22) (m := 117)
      exterior_base_part_02_4037_checked
      exterior_base_part_03_4037_checked))
    (by decide +kernel)

#print axioms exterior_base_4037_checked

end OMA.Erdos1052Z11ExteriorCatalogAt4037
