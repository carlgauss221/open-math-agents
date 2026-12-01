import Erdos1052Z11FarTerminalMultiplierCoverage4018CoreFirst
import Erdos1052Z11FarTerminalMultiplierCoverage4018CoreSecond
import Erdos1052Z11FarTerminalMultiplierCoverage4018PrefixPart00
import Erdos1052Z11FarTerminalMultiplierCoverage4018PrefixPart01
import Erdos1052Z11FarTerminalMultiplierCoverage4018PrefixPart02
import Erdos1052Z11FarTerminalMultiplierCoverage4018PrefixPart03
import Erdos1052Z11FarTerminalMultiplierCoverage4018PrefixPart04
import Erdos1052Z11FarTerminalMultiplierCoverage4018PrefixPart05
import Erdos1052Z11FarTerminalMultiplierCoverage4018PrefixPart06
import Erdos1052Z11FarTerminalMultiplierCoverage4018PrefixPart07
import Erdos1052Z11FarTerminalMultiplierCoverage4018PrefixPart08
import Erdos1052Z11FarTerminalMultiplierCoverage4018PrefixPart09
import Erdos1052Z11FarTerminalMultiplierCoverage4018PrefixPart10
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTerminalMultiplierCoverage4018

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList farNinePrimeList)
open OMA.Erdos1052Z11FarTerminalMultiplierData4018 (farTerminalMultiplierList4018)
open private free from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

private theorem far_terminal_prefix_products_checked4018 :
    farTerminalPrefixFactors4018.all farTerminalPrefixProductCheck4018 = true :=
  far_terminal_prefix_checks_of_full_slice4018 (n := 33) (by decide +kernel)
    (join_far_terminal_prefix_slices4018 (i := 0) (n := 5) (m := 28)
      (join_far_terminal_prefix_slices4018 (i := 0) (n := 2) (m := 3)
      (join_far_terminal_prefix_slices4018 (i := 0) (n := 1) (m := 1)
      far_terminal_prefix_slice_00_checked4018
      far_terminal_prefix_slice_01_checked4018)
      (join_far_terminal_prefix_slices4018 (i := 2) (n := 1) (m := 2)
      far_terminal_prefix_slice_02_checked4018
      (join_far_terminal_prefix_slices4018 (i := 3) (n := 1) (m := 1)
      far_terminal_prefix_slice_03_checked4018
      far_terminal_prefix_slice_04_checked4018)))
      (join_far_terminal_prefix_slices4018 (i := 5) (n := 3) (m := 25)
      (join_far_terminal_prefix_slices4018 (i := 5) (n := 1) (m := 2)
      far_terminal_prefix_slice_05_checked4018
      (join_far_terminal_prefix_slices4018 (i := 6) (n := 1) (m := 1)
      far_terminal_prefix_slice_06_checked4018
      far_terminal_prefix_slice_07_checked4018))
      (join_far_terminal_prefix_slices4018 (i := 8) (n := 1) (m := 24)
      far_terminal_prefix_slice_08_checked4018
      (join_far_terminal_prefix_slices4018 (i := 9) (n := 2) (m := 22)
      far_terminal_prefix_slice_09_checked4018
      far_terminal_prefix_slice_10_checked4018))))

/-- A bounded product of unused core factors occurs in the terminal catalog. -/
theorem far_terminal_core_multiplier_mem4018 {b : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hF : F ⊆ free b) (hProd : (∏ f ∈ F, f) ≤ 2506999201691867133929583811123664361881) :
    (∏ f ∈ F, f) ∈ farTerminalMultiplierList4018 := by
  have hCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
    simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
  rcases hCases with rfl | rfl
  · exact far_terminal_core_multiplier_mem4018_of_check far_terminal_core_first_checked4018 hb hF hProd
  · exact far_terminal_core_multiplier_mem4018_of_check far_terminal_core_second_checked4018 hb hF hProd

/-- A bounded product of a prefix candidate and a core multiplier occurs in the terminal catalog. -/
theorem far_terminal_prefix_multiplier_mem4018 {A d : ℕ}
    (hd : d ∈ farNinePrimeList) (hA : A ∈ farTwoFreeMultiplierList)
    (hProd : A * d ≤ 2506999201691867133929583811123664361881) : A * d ∈ farTerminalMultiplierList4018 :=
  far_terminal_prefix_multiplier_mem4018_of_check far_terminal_prefix_products_checked4018 hd hA hProd

#print axioms far_terminal_core_multiplier_mem4018
#print axioms far_terminal_prefix_multiplier_mem4018

end OMA.Erdos1052Z11FarTerminalMultiplierCoverage4018
