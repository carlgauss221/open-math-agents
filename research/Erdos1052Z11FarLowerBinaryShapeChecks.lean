import Erdos1052Z11FarLowerBinaryShapeTransfer
import Erdos1052Z11FarLowerBinaryShapeFirstCoreChecks
import Erdos1052Z11FarLowerBinaryShapeFirstCatalogChecks
import Erdos1052Z11FarLowerBinaryShapeSecondCoreChecks
import Erdos1052Z11FarLowerBinaryShapeSecondCatalogChecks

namespace OMA.Erdos1052Z11FarLowerBinaryShapeChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarLowerBinaryCatalog (farLowerBinaryHalfIndices)
open OMA.Erdos1052Z11FarLowerBinaryShapeTransfer
  (lowerBinaryCoreShapeCheck lowerBinaryCatalogShapeCheck lower_binary_shape_not_dvd_of_shape_checks)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeTransfer
  (high_shape_core_inputs_eq high_shape_free_inputs_eq high_shape_catalog_inputs_eq)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarShortElevenSeedShapes (FarShortPrimeSmallSeedShape)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

private theorem core_shapes_checked {b : ℕ} (hb : b ∈ partners) :
    lowerBinaryCoreShapeCheck b (farSmallBinaryCoreMultiplierList b) = true := by
  rw [lowerBinaryCoreShapeCheck, ← high_shape_core_inputs_eq hb, ← high_shape_free_inputs_eq hb]
  have hCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
    simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
  rcases hCases with rfl | rfl
  · exact lower_binary_shape_first_core_checked
  · exact lower_binary_shape_second_core_checked

private theorem catalog_shapes_checked {b : ℕ} (hb : b ∈ partners) :
    lowerBinaryCatalogShapeCheck b farNinePrimeList = true := by
  rw [lowerBinaryCatalogShapeCheck, ← high_shape_catalog_inputs_eq, ← high_shape_free_inputs_eq hb]
  have hCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
    simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
  rcases hCases with rfl | rfl
  · exact lower_binary_shape_first_catalog_checked
  · exact lower_binary_shape_second_catalog_checked

/-- No small prime of an allowed successor shape divides the binary seed at a
half-index in the lower far catalog. -/
theorem far_lower_binary_shape_not_dvd {b s q : ℕ} (hb : b ∈ partners)
    (hs : s ∈ farLowerBinaryHalfIndices) (hLo : 58922351164924629223 ≤ q)
    (hHi : q ≤ 10 ^ 34) (hOrder : 4 * s ∣ q - 1) (hShape : FarShortPrimeSmallSeedShape b q) :
    ¬ q ∣ 2 ^ (2 * s) + 1 :=
  lower_binary_shape_not_dvd_of_shape_checks (core_shapes_checked hb) (catalog_shapes_checked hb)
    hs hLo hHi hOrder hShape

#print axioms far_lower_binary_shape_not_dvd

end OMA.Erdos1052Z11FarLowerBinaryShapeChecks
