import Erdos1052Z11FarUpperMiddleElevenNestedKernel
import Erdos1052Z11FarShortElevenSharedCatalogKernel
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarTenthSuccessorShape (far_nine_prime_list_floor)
open OMA.Erdos1052Z11FarShortCappedPowers (earlierValues)
open OMA.Erdos1052Z11FarShortElevenSeedShapes (farShortSingleFreeMultipliers)
open OMA.Erdos1052Z11FarShortElevenPrimeNested (shortSharedFreeMultipliers)
open OMA.Erdos1052Z11FarUpperMiddleElevenShapeCheck (upperMiddleElevenMultiplierCheck)
open private nestedFreeCheck predecessorGcd from Erdos1052Z11FarUpperMiddleElevenNestedKernel
open private shared_free_mem free_bound earlier_values_empty from Erdos1052Z11FarShortElevenSharedCatalogKernel

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

private def sharedPredecessorCheck (z : ℕ) : Bool :=
  if 58922351164924629223 ≤ z ∧ z % 3 = 1 ∧ predecessorGcd z = 1 then
    shortSharedFreeMultipliers.all fun f =>
      if 2 * (z * f) ≤ 10 ^ 34 + 1 then upperMiddleElevenMultiplierCheck 13 (z * f) else true
  else true

private def sharedBaseCheck (M : ℕ) : Bool :=
  (earlierValues M).all sharedPredecessorCheck

def sharedCatalogCheck (catalog : List ℕ) : Bool :=
  catalog.all fun d => shortSharedFreeMultipliers.all fun f => sharedBaseCheck (d * f)

private theorem nested_base_of_shared {b M : ℕ} (hb : b ∈ partners)
    (hShared : sharedBaseCheck M = true) : nestedBaseCheck b M = true := by
  unfold nestedBaseCheck
  apply List.all_eq_true.mpr
  intro z hz
  have hChecked : sharedPredecessorCheck z = true := List.all_eq_true.mp hShared z hz
  unfold nestedFreeCheck sharedPredecessorCheck at *
  by_cases hzGood : 58922351164924629223 ≤ z ∧ z % 3 = 1 ∧ predecessorGcd z = 1
  · rw [if_pos hzGood] at hChecked ⊢
    apply List.all_eq_true.mpr
    intro f hf
    by_cases hfCap : 2 * (z * f) ≤ 10 ^ 34 + 1
    · exact List.all_eq_true.mp hChecked f (shared_free_mem hb hf (free_bound hzGood.1 hfCap))
    · simp only [if_neg hfCap]
  · rw [if_neg hzGood]

/-- The bounded predecessor computation gives the catalog check for either core. -/
theorem nested_catalog_of_shared {b : ℕ} (hb : b ∈ partners)
    (hChecked : sharedCatalogCheck farNinePrimeList = true) :
    nestedCatalogCheck b farNinePrimeList = true := by
  unfold nestedCatalogCheck
  apply List.all_eq_true.mpr
  intro d hd
  have hList := List.all_eq_true.mp hChecked d hd
  apply List.all_eq_true.mpr
  intro f hf
  by_cases hCap : f ≤ 10 ^ 14
  · exact nested_base_of_shared hb (List.all_eq_true.mp hList f (shared_free_mem hb hf hCap))
  · have hBeyond : (5 * 10 ^ 33 + 1) / 2 < d * f := by
      by_contra! hWithin
      have hProduct : 2 * (d * f) ≤ 10 ^ 34 + 1 :=
        (Nat.mul_le_mul_left 2 hWithin).trans (by decide +kernel)
      exact hCap (free_bound (far_nine_prime_list_floor hd) hProduct)
    simp [nestedBaseCheck, earlier_values_empty hBeyond]

#print axioms nested_catalog_of_shared

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
