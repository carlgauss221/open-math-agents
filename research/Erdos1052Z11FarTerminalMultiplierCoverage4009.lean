import Erdos1052Z11FarTerminalMultiplierCoverage4009CoreFirst
import Erdos1052Z11FarTerminalMultiplierCoverage4009CoreSecond
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart00
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart01
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart02
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart03
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart04
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart05
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart06
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart07
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart08
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart09
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart10
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart11
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart12
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart13
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart14
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart15
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart16
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart17
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart18
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart19
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart20
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart21
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart22
import Erdos1052Z11FarTerminalMultiplierCoverage4009PrefixPart23
import Erdos1052Z11FarTerminalMultiplierCoverage4009PairPart00
import Erdos1052Z11FarTerminalMultiplierCoverage4009PairPart01
import Erdos1052Z11FarTerminalMultiplierCoverage4009PairPart02
import Erdos1052Z11FarTerminalMultiplierCoverage4009PairPart03
import Erdos1052Z11FarTerminalMultiplierCoverage4009PairPart04
import Erdos1052Z11FarTerminalMultiplierCoverage4009PairPart05
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTerminalMultiplierCoverage4009

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList farNinePrimeList)
open OMA.Erdos1052Z11FarTerminalMultiplierData4009 (farTerminalMultiplierList4009)
open private free from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

private theorem far_terminal_prefix_products_checked4009 :
    farTerminalPrefixFactors4009.all farTerminalPrefixProductCheck4009 = true :=
  product_checks_of_full_slice (n := 71) (by decide +kernel)
    (join_product_check_slices (i := 0) (n := 12) (m := 59)
      (join_product_check_slices (i := 0) (n := 6) (m := 6)
        (join_product_check_slices (i := 0) (n := 3) (m := 3)
          (join_product_check_slices (i := 0) (n := 1) (m := 2)
            far_terminal_prefix_slice_00_checked4009
            (join_product_check_slices (i := 1) (n := 1) (m := 1)
              far_terminal_prefix_slice_01_checked4009
              far_terminal_prefix_slice_02_checked4009))
          (join_product_check_slices (i := 3) (n := 1) (m := 2)
            far_terminal_prefix_slice_03_checked4009
            (join_product_check_slices (i := 4) (n := 1) (m := 1)
              far_terminal_prefix_slice_04_checked4009
              far_terminal_prefix_slice_05_checked4009)))
        (join_product_check_slices (i := 6) (n := 3) (m := 3)
          (join_product_check_slices (i := 6) (n := 1) (m := 2)
            far_terminal_prefix_slice_06_checked4009
            (join_product_check_slices (i := 7) (n := 1) (m := 1)
              far_terminal_prefix_slice_07_checked4009
              far_terminal_prefix_slice_08_checked4009))
          (join_product_check_slices (i := 9) (n := 1) (m := 2)
            far_terminal_prefix_slice_09_checked4009
            (join_product_check_slices (i := 10) (n := 1) (m := 1)
              far_terminal_prefix_slice_10_checked4009
              far_terminal_prefix_slice_11_checked4009))))
      (join_product_check_slices (i := 12) (n := 11) (m := 48)
        (join_product_check_slices (i := 12) (n := 3) (m := 8)
          (join_product_check_slices (i := 12) (n := 1) (m := 2)
            far_terminal_prefix_slice_12_checked4009
            (join_product_check_slices (i := 13) (n := 1) (m := 1)
              far_terminal_prefix_slice_13_checked4009
              far_terminal_prefix_slice_14_checked4009))
          (join_product_check_slices (i := 15) (n := 2) (m := 6)
            far_terminal_prefix_slice_15_checked4009
            (join_product_check_slices (i := 17) (n := 3) (m := 3)
              far_terminal_prefix_slice_16_checked4009
              far_terminal_prefix_slice_17_checked4009)))
        (join_product_check_slices (i := 23) (n := 11) (m := 37)
          (join_product_check_slices (i := 23) (n := 3) (m := 8)
            far_terminal_prefix_slice_18_checked4009
            (join_product_check_slices (i := 26) (n := 4) (m := 4)
              far_terminal_prefix_slice_19_checked4009
              far_terminal_prefix_slice_20_checked4009))
          (join_product_check_slices (i := 34) (n := 5) (m := 32)
            far_terminal_prefix_slice_21_checked4009
            (join_product_check_slices (i := 39) (n := 8) (m := 24)
              far_terminal_prefix_slice_22_checked4009
              far_terminal_prefix_slice_23_checked4009)))))

private theorem far_terminal_pair_products_checked4009 :
    farTerminalPairFactors4009.all farTerminalPairProductCheck4009 = true :=
  product_checks_of_full_slice (n := 51) (by decide +kernel)
    (join_product_check_slices (i := 0) (n := 15) (m := 36)
      (join_product_check_slices (i := 0) (n := 4) (m := 11)
        far_terminal_pair_slice_00_checked4009
        (join_product_check_slices (i := 4) (n := 5) (m := 6)
          far_terminal_pair_slice_01_checked4009
          far_terminal_pair_slice_02_checked4009))
      (join_product_check_slices (i := 15) (n := 9) (m := 27)
        far_terminal_pair_slice_03_checked4009
        (join_product_check_slices (i := 24) (n := 15) (m := 12)
          far_terminal_pair_slice_04_checked4009
          far_terminal_pair_slice_05_checked4009)))

/-- A bounded product of unused core factors occurs in the terminal catalog. -/
theorem far_terminal_core_multiplier_mem4009 {b : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hF : F ⊆ free b) (hProd : (∏ f ∈ F, f) ≤ 174453670886172399589153251066476186022133777) :
    (∏ f ∈ F, f) ∈ farTerminalMultiplierList4009 := by
  have hCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
    simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
  rcases hCases with rfl | rfl
  · exact far_terminal_core_multiplier_mem4009_of_check far_terminal_core_first_checked4009 hb hF hProd
  · exact far_terminal_core_multiplier_mem4009_of_check far_terminal_core_second_checked4009 hb hF hProd

/-- A bounded product of a prefix candidate and a core multiplier occurs in the terminal catalog. -/
theorem far_terminal_prefix_multiplier_mem4009 {A d : ℕ}
    (hd : d ∈ farNinePrimeList) (hA : A ∈ farTwoFreeMultiplierList)
    (hProd : A * d ≤ 174453670886172399589153251066476186022133777) : A * d ∈ farTerminalMultiplierList4009 :=
  far_terminal_prefix_multiplier_mem4009_of_check far_terminal_prefix_products_checked4009 hd hA hProd

/-- A bounded product of distinct prefix candidates occurs in the terminal catalog. -/
theorem far_terminal_pair_multiplier_mem4009 {d e : ℕ}
    (hd : d ∈ farNinePrimeList) (he : e ∈ farNinePrimeList) (hLt : d < e)
    (hProd : d * e ≤ 174453670886172399589153251066476186022133777) :
    d * e ∈ farTerminalMultiplierList4009 :=
  far_terminal_pair_multiplier_mem4009_of_check far_terminal_pair_products_checked4009 hd he hLt hProd

#print axioms far_terminal_core_multiplier_mem4009
#print axioms far_terminal_prefix_multiplier_mem4009
#print axioms far_terminal_pair_multiplier_mem4009

end OMA.Erdos1052Z11FarTerminalMultiplierCoverage4009
