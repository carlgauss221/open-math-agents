import Erdos1052Z11FarSmallBinaryMultiplierData
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Chain

namespace OMA.Erdos1052Z11FarSmallBinaryCoreMultipliers

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData
open private free freeList from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 20000
set_option maxHeartbeats 11000000

-- Structural recursion makes both list traversals reducible by the kernel.
private def mergeWithFuel : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeWithFuel n xs (y :: ys)
    else y :: mergeWithFuel n (x :: xs) ys

private theorem mem_mergeWithFuel {n : ℕ} {xs ys : List ℕ} {d : ℕ} :
    d ∈ mergeWithFuel n xs ys ↔ d ∈ xs ∨ d ∈ ys := by
  induction n generalizing xs ys with
  | zero => simp [mergeWithFuel]
  | succ n ih =>
    cases xs with
    | nil => simp [mergeWithFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeWithFuel]
      | cons y ys =>
        by_cases h : x ≤ y
        · simp [mergeWithFuel, h, ih, or_assoc]
        · simp [mergeWithFuel, h, ih, or_assoc, or_left_comm]

private theorem length_mergeWithFuel (n : ℕ) (xs ys : List ℕ) :
    (mergeWithFuel n xs ys).length = xs.length + ys.length := by
  induction n generalizing xs ys with
  | zero => simp [mergeWithFuel]
  | succ n ih =>
    cases xs with
    | nil => simp [mergeWithFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeWithFuel]
      | cons y ys =>
        by_cases h : x ≤ y <;> simp [mergeWithFuel, h, ih] <;> omega

private def sortWithFuel : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | n + 1, xs =>
    if xs.length ≤ 1 then xs
    else
      let mid := xs.length / 2
      mergeWithFuel xs.length (sortWithFuel n (xs.take mid)) (sortWithFuel n (xs.drop mid))

private theorem mem_sortWithFuel {n : ℕ} {xs : List ℕ} {d : ℕ} :
    d ∈ sortWithFuel n xs ↔ d ∈ xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    by_cases h : xs.length ≤ 1
    · simp [sortWithFuel, h]
    · simp only [sortWithFuel, h, if_false, mem_mergeWithFuel, ih]
      rw [← List.mem_append, List.take_append_drop]

private def sortedCoreMultipliers (b : ℕ) : List ℕ :=
  mergeWithFuel 749 farSmallBinaryCommonMultipliers
    (if b = 57541523965341613 then farSmallBinaryFirstOnlyMultipliers
      else farSmallBinarySecondOnlyMultipliers)

private theorem mem_sortedCoreMultipliers {b d : ℕ} :
    d ∈ sortedCoreMultipliers b ↔ d ∈ farSmallBinaryCoreMultiplierList b := by
  simp only [sortedCoreMultipliers, farSmallBinaryCoreMultiplierList,
    mem_mergeWithFuel, List.mem_append]

private def boundedProducts (b k : ℕ) : List ℕ :=
  ((List.sublistsLen k (freeList b)).map List.prod).filter (fun d => decide (2 * d ≤ 10 ^ 45))

private theorem prod_mem_boundedProducts {b : ℕ} {F : Finset ℕ}
    (hF : F ⊆ free b) (hBound : 2 * (∏ d ∈ F, d) ≤ 10 ^ 45) :
    (∏ d ∈ F, d) ∈ boundedProducts b F.card := by
  have hFle : F.val ≤ (freeList b : Multiset ℕ) := by
    apply Finset.val_le_iff_val_subset.mpr
    intro d hd
    exact Multiset.mem_coe.mpr (List.mem_toFinset.mp (hF (Finset.mem_val.mp hd)))
  have hPower : F.val ∈ Multiset.powersetCard F.card (freeList b : Multiset ℕ) :=
    Multiset.mem_powersetCard.mpr ⟨hFle, rfl⟩
  rw [Multiset.powersetCard_coe] at hPower
  obtain ⟨ds, hDs, hEq⟩ := List.mem_map.mp (Multiset.mem_coe.mp hPower)
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨ds, hDs, ?_⟩, decide_eq_true hBound⟩
  calc
    ds.prod = (ds : Multiset ℕ).prod := (Multiset.prod_coe ds).symm
    _ = F.val.prod := congrArg Multiset.prod hEq
    _ = ∏ d ∈ F, d := Finset.prod_val F

private def productsCovered (b k : ℕ) : Prop :=
  (sortWithFuel 11 (boundedProducts b k)).isSublist (sortedCoreMultipliers b) = true

private theorem first_products_0 : productsCovered 57541523965341613 0 := by
  unfold productsCovered
  decide +kernel

private theorem first_products_1 : productsCovered 57541523965341613 1 := by
  unfold productsCovered
  decide +kernel

private theorem first_products_2 : productsCovered 57541523965341613 2 := by
  unfold productsCovered
  decide +kernel

private theorem first_products_3 : productsCovered 57541523965341613 3 := by
  unfold productsCovered
  decide +kernel

private theorem first_products_4 : productsCovered 57541523965341613 4 := by
  unfold productsCovered
  decide +kernel

private theorem first_products {k : ℕ} (hk : k ≤ 4) :
    productsCovered 57541523965341613 k := by
  have hCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl
  · exact first_products_0
  · exact first_products_1
  · exact first_products_2
  · exact first_products_3
  · exact first_products_4

private theorem second_products_0 : productsCovered 57541523968855453 0 := by
  unfold productsCovered
  decide +kernel

private theorem second_products_1 : productsCovered 57541523968855453 1 := by
  unfold productsCovered
  decide +kernel

private theorem second_products_2 : productsCovered 57541523968855453 2 := by
  unfold productsCovered
  decide +kernel

private theorem second_products_3 : productsCovered 57541523968855453 3 := by
  unfold productsCovered
  decide +kernel

private theorem second_products_4 : productsCovered 57541523968855453 4 := by
  unfold productsCovered
  decide +kernel

private theorem second_products {k : ℕ} (hk : k ≤ 4) :
    productsCovered 57541523968855453 k := by
  have hCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl
  · exact second_products_0
  · exact second_products_1
  · exact second_products_2
  · exact second_products_3
  · exact second_products_4


/-- Every bounded product of at most four distinct free core factors occurs in
the multiplier catalog for its far core. -/
theorem far_small_binary_core_multiplier_mem {b : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hF : F ⊆ free b)
    (hCard : F.card ≤ 4) (hBound : 2 * (∏ d ∈ F, d) ≤ 10 ^ 45) :
    (∏ d ∈ F, d) ∈ farSmallBinaryCoreMultiplierList b := by
  have hbCases : ∀ d ∈ partners, d = 57541523965341613 ∨ d = 57541523968855453 := by
    decide +kernel
  have hChecked : productsCovered b F.card := by
    rcases hbCases b hb with rfl | rfl
    · exact first_products hCard
    · exact second_products hCard
  have hSorted : (∏ d ∈ F, d) ∈ sortWithFuel 11 (boundedProducts b F.card) :=
    mem_sortWithFuel.mpr (prod_mem_boundedProducts hF hBound)
  exact mem_sortedCoreMultipliers.mp ((List.isSublist_iff_sublist.mp hChecked).subset hSorted)

private theorem multiplier_card_eq_length (b : ℕ)
    (hSorted : (sortedCoreMultipliers b).IsChain (· < ·)) :
    (farSmallBinaryCoreMultiplierList b).toFinset.card = (sortedCoreMultipliers b).length := by
  have hEq : (farSmallBinaryCoreMultiplierList b).toFinset = (sortedCoreMultipliers b).toFinset := by
    ext d
    simp only [List.mem_toFinset, mem_sortedCoreMultipliers]
  rw [hEq]
  exact List.toFinset_card_of_nodup ((List.isChain_iff_pairwise.mp hSorted).imp Nat.ne_of_lt)

theorem far_small_binary_core_multiplier_counts :
    (farSmallBinaryCoreMultiplierList 57541523965341613).toFinset.card = 712 ∧
    (farSmallBinaryCoreMultiplierList 57541523968855453).toFinset.card = 749 := by
  constructor
  · rw [multiplier_card_eq_length _ (by decide +kernel)]
    unfold sortedCoreMultipliers
    rw [length_mergeWithFuel]
    decide +kernel
  · rw [multiplier_card_eq_length _ (by decide +kernel)]
    unfold sortedCoreMultipliers
    rw [length_mergeWithFuel]
    decide +kernel

#print axioms far_small_binary_core_multiplier_mem
#print axioms far_small_binary_core_multiplier_counts

end OMA.Erdos1052Z11FarSmallBinaryCoreMultipliers
