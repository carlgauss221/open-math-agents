import Erdos1052Z11FarTerminalHeavyMultiplierCoverageAt2362Part00
import Erdos1052Z11FarTerminalHeavyMultiplierCoverageAt2362Part01
import Erdos1052Z11FarTerminalHeavyMultiplierCoverageAt2362Part02
import Erdos1052Z11FarTerminalHeavyMultiplierCoverageAt2362Part03
import Erdos1052Z11FarTerminalHeavyMultiplierCoverageAt2362Part04
import Erdos1052Z11FarTerminalHeavyMultiplierCoverageAt2362Part05
import Erdos1052Z11FarTerminalHeavyMultiplierCoverageAt2362Part06

namespace OMA.Erdos1052Z11FarTerminalHeavyMultiplierCoverageAt2362

open OMA.Erdos1052Z11FarTerminalHeavySupportDataAt2362 (farTerminalHeavyMultiplierList)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList farNinePrimeList)
open OMA.Erdos1052Z11HighSmallExteriorCatalog (highSmallExteriorCatalog)

private theorem far_terminal_heavy_multiplier_checks :
    highSmallExteriorCatalog.all farTerminalHeavyMultiplierCheck = true :=
  far_terminal_heavy_multiplier_check_of_full_slice (n := 37) (by decide +kernel)
    (join_far_terminal_heavy_multiplier_slices (i := 0) (n := 12) (m := 25)
      (join_far_terminal_heavy_multiplier_slices (i := 0) (n := 1) (m := 11)
      far_terminal_heavy_multiplier_slice_00_checked
      (join_far_terminal_heavy_multiplier_slices (i := 1) (n := 3) (m := 8)
      far_terminal_heavy_multiplier_slice_01_checked
      far_terminal_heavy_multiplier_slice_02_checked))
      (join_far_terminal_heavy_multiplier_slices (i := 12) (n := 14) (m := 11)
      (join_far_terminal_heavy_multiplier_slices (i := 12) (n := 7) (m := 7)
      far_terminal_heavy_multiplier_slice_03_checked
      far_terminal_heavy_multiplier_slice_04_checked)
      (join_far_terminal_heavy_multiplier_slices (i := 26) (n := 8) (m := 3)
      far_terminal_heavy_multiplier_slice_05_checked
      far_terminal_heavy_multiplier_slice_06_checked)))

/-- The bounded products from the heavy-exterior catalog occur in the terminal multiplier table. -/
theorem far_terminal_heavy_multiplier_mem {A B : ℕ}
    (hA : A ∈ highSmallExteriorCatalog) (hB : B ∈ farTwoFreeMultiplierList ∨ B ∈ farNinePrimeList)
    (hCap : A * B ≤ 73743622687695456138006480672450173486484170086073067) : A * B ∈ farTerminalHeavyMultiplierList :=
  far_terminal_heavy_multiplier_mem_of_check far_terminal_heavy_multiplier_checks hA hB hCap

#print axioms far_terminal_heavy_multiplier_mem

end OMA.Erdos1052Z11FarTerminalHeavyMultiplierCoverageAt2362
