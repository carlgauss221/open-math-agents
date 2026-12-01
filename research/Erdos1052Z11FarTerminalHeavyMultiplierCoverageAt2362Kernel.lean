import Erdos1052Z11FarTerminalHeavySupportDataAt2362
import Erdos1052Z11HighSmallExteriorCatalogKernel
import Erdos1052Z11FarNineCatalogData

namespace OMA.Erdos1052Z11FarTerminalHeavyMultiplierCoverageAt2362

open OMA.Erdos1052Z11FarTerminalHeavySupportDataAt2362 (farTerminalHeavyMultiplierList)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList farNinePrimeList)
open OMA.Erdos1052Z11HighSmallExteriorCatalog (highSmallExteriorCatalog)

private def multiplierCap : ℕ := 73743622687695456138006480672450173486484170086073067

/-- The check for one heavy small exterior and all possible second factors. -/
def farTerminalHeavyMultiplierCheck (A : ℕ) : Bool :=
  (farTwoFreeMultiplierList ++ farNinePrimeList).all fun B =>
    let M := A * B
    if M ≤ multiplierCap then farTerminalHeavyMultiplierList.contains M else true

def farTerminalHeavyMultiplierSlice (start len : ℕ) : Bool :=
  ((highSmallExteriorCatalog.drop start).take len).all farTerminalHeavyMultiplierCheck

theorem join_far_terminal_heavy_multiplier_slices {i n m : ℕ}
    (hLeft : farTerminalHeavyMultiplierSlice i n = true)
    (hRight : farTerminalHeavyMultiplierSlice (i + n) m = true) :
    farTerminalHeavyMultiplierSlice i (n + m) = true := by
  unfold farTerminalHeavyMultiplierSlice at *
  simp only [List.take_add, List.all_append, List.drop_drop, hLeft, hRight, Bool.and_self]

theorem far_terminal_heavy_multiplier_check_of_full_slice {n : ℕ}
    (hLength : highSmallExteriorCatalog.length = n)
    (hCheck : farTerminalHeavyMultiplierSlice 0 n = true) :
    highSmallExteriorCatalog.all farTerminalHeavyMultiplierCheck = true := by
  simpa only [farTerminalHeavyMultiplierSlice, List.drop_zero, ← hLength, List.take_length] using hCheck

theorem far_terminal_heavy_multiplier_mem_of_check {A B : ℕ}
    (hChecked : highSmallExteriorCatalog.all farTerminalHeavyMultiplierCheck = true)
    (hA : A ∈ highSmallExteriorCatalog) (hB : B ∈ farTwoFreeMultiplierList ∨ B ∈ farNinePrimeList)
    (hCap : A * B ≤ 73743622687695456138006480672450173486484170086073067) :
    A * B ∈ farTerminalHeavyMultiplierList := by
  have hRow := List.all_eq_true.mp hChecked A hA
  have hEntry := List.all_eq_true.mp hRow B (List.mem_append.mpr hB)
  change (if A * B ≤ multiplierCap then farTerminalHeavyMultiplierList.contains (A * B) else true) = true at hEntry
  have hBound : A * B ≤ multiplierCap := hCap
  exact List.contains_iff_mem.mp (by simpa only [if_pos hBound] using hEntry)

#print axioms far_terminal_heavy_multiplier_mem_of_check

end OMA.Erdos1052Z11FarTerminalHeavyMultiplierCoverageAt2362
