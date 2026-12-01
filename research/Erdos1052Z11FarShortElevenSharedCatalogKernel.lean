import Erdos1052Z11FarShortElevenPrimeNestedKernel
import Erdos1052Z11FarTenthSuccessorShape
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarShortElevenPrimeNested

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarTenthSuccessorShape (far_nine_prime_list_floor)
open OMA.Erdos1052Z11FarShortCappedPowers (earlierValues cappedPowerMultiples)
open OMA.Erdos1052Z11FarShortElevenSeedShapes
  (farShortSingleFreeMultipliers farShortElevenMultiplierCheck)
open private nestedFreeCheck predecessorGcd from Erdos1052Z11FarShortElevenPrimeNestedKernel

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

/-- Free factors below the successor cutoff, combined across the two cores. -/
def shortSharedFreeMultipliers : List ℕ :=
  [1, 907039141, 2147477503, 2147483647, 2618044087, 3429742051, 16240345087,
   27437936767, 165030587263, 1965081755647, 2078764168447]

private theorem shared_free_mem {b f : ℕ} (hb : b ∈ partners)
    (hf : f ∈ farShortSingleFreeMultipliers b) (hCap : f ≤ 10 ^ 14) :
    f ∈ shortSharedFreeMultipliers :=
  (by decide +kernel : ∀ b ∈ partners, ∀ f ∈ farShortSingleFreeMultipliers b,
    f ≤ 10 ^ 14 → f ∈ shortSharedFreeMultipliers) b hb f hf hCap

private theorem free_bound {z f : ℕ} (hFloor : 58922351164924629223 ≤ z)
    (hProduct : 2 * (z * f) ≤ 10 ^ 34 + 1) : f ≤ 10 ^ 14 := by
  by_contra! hLarge
  have hMin : (58922351164924629223 : ℕ) * (10 ^ 14 + 1) ≤ z * f :=
    Nat.mul_le_mul hFloor (Nat.succ_le_of_lt hLarge)
  exact (by decide +kernel : (10 : ℕ) ^ 34 + 1 < 2 * (58922351164924629223 * (10 ^ 14 + 1))).not_ge
    ((Nat.mul_le_mul_left 2 hMin).trans hProduct)

private def sharedPredecessorCheck (z : ℕ) : Bool :=
  if 58922351164924629223 ≤ z ∧ z % 3 = 1 ∧ predecessorGcd z = 1 then
    shortSharedFreeMultipliers.all fun f =>
      if 2 * (z * f) ≤ 10 ^ 34 + 1 then farShortElevenMultiplierCheck 13 (z * f) else true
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

private theorem earlier_values_empty {M : ℕ} (hM : (5 * 10 ^ 33 + 1) / 2 < M) :
    earlierValues M = [] := by
  unfold earlierValues
  rw [cappedPowerMultiples, if_neg hM.not_ge]
  rfl

/-- A single shared catalog computation covers both cores. -/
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

end OMA.Erdos1052Z11FarShortElevenPrimeNested
