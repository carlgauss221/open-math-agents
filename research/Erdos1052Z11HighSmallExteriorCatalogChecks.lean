import Erdos1052Z11HighSmallExteriorCatalogChecksPart00
import Erdos1052Z11HighSmallExteriorCatalogChecksPart01
import Erdos1052Z11HighSmallExteriorCatalogChecksPart02
import Erdos1052Z11HighSmallExteriorCatalogChecksPart03
import Erdos1052Z11HighSmallExteriorCatalogChecksPart04
import Erdos1052Z11HighSmallExteriorCatalogChecksPart05
import Erdos1052Z11HighSmallExteriorCatalogChecksPart06
import Erdos1052Z11HighSmallExteriorCatalogChecksPart07
import Erdos1052Z11HighSmallExteriorCatalogChecksPart08
import Erdos1052Z11HighSmallExteriorCatalogChecksPart09
import Erdos1052Z11HighSmallExteriorCatalogChecksPart10
import Erdos1052Z11HighSmallExteriorCatalogChecksPart11
import Erdos1052Z11HighSmallExteriorCatalogChecksPart12
import Erdos1052Z11HighSmallExteriorCatalogChecksPart13

namespace OMA.Erdos1052Z11HighSmallExteriorCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem high_small_exterior_rows_checked : highSmallExteriorRows.all highSmallExteriorRowCheck = true :=
  high_small_exterior_rows_of_full_slice (n := 324) (by decide +kernel)
    (join_high_small_exterior_row_slices (i := 0) (n := 73) (m := 251)
      (join_high_small_exterior_row_slices (i := 0) (n := 8) (m := 65)
      (join_high_small_exterior_row_slices (i := 0) (n := 2) (m := 6)
      high_small_exterior_slice_00_checked
      (join_high_small_exterior_row_slices (i := 2) (n := 2) (m := 4)
      high_small_exterior_slice_01_checked
      high_small_exterior_slice_02_checked))
      (join_high_small_exterior_row_slices (i := 8) (n := 29) (m := 36)
      (join_high_small_exterior_row_slices (i := 8) (n := 6) (m := 23)
      high_small_exterior_slice_03_checked
      high_small_exterior_slice_04_checked)
      (join_high_small_exterior_row_slices (i := 37) (n := 17) (m := 19)
      high_small_exterior_slice_05_checked
      high_small_exterior_slice_06_checked)))
      (join_high_small_exterior_row_slices (i := 73) (n := 72) (m := 179)
      (join_high_small_exterior_row_slices (i := 73) (n := 19) (m := 53)
      high_small_exterior_slice_07_checked
      (join_high_small_exterior_row_slices (i := 92) (n := 23) (m := 30)
      high_small_exterior_slice_08_checked
      high_small_exterior_slice_09_checked))
      (join_high_small_exterior_row_slices (i := 145) (n := 85) (m := 94)
      (join_high_small_exterior_row_slices (i := 145) (n := 21) (m := 64)
      high_small_exterior_slice_10_checked
      high_small_exterior_slice_11_checked)
      (join_high_small_exterior_row_slices (i := 230) (n := 64) (m := 30)
      high_small_exterior_slice_12_checked
      high_small_exterior_slice_13_checked))))

#print axioms high_small_exterior_rows_checked

end OMA.Erdos1052Z11HighSmallExteriorCatalog
