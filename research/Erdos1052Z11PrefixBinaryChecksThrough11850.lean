import Erdos1052Z11Core45SixLargeIndexCases
import Erdos1052Z11NearPrefixSeedsBelow2764
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11PrefixBinaryChecksThrough11850

open OMA.Erdos1052Z11Core45SixLargeIndexCases (sixLargeAtTwentyBinaryHalfIndices)
open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FarPrefixSeedsBelow2764 (far_prefix_prime_not_dvd_binary_below_2764)
open OMA.Erdos1052Z11NearPrefixSeedsBelow2764 (near_prefix_prime_not_dvd_binary_below_2764)
open private earlyBinaryCell from Erdos1052Z11EarlyNearSeedPrefixExclusion
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3
  nearNinePrimeTreePart4 nearNinePrimeTreePart5 nearNinePrimeTreePart6
  nearNinePrimeTreePart7 nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 19000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 12000

private def additionalHalves : List ℕ := [2897, 2971, 3011, 3041, 3083, 3217, 3251, 4019]

private theorem half_mem_cases {s : ℕ}
    (hs : s ∈ sixLargeAtTwentyBinaryHalfIndices) (hMax : s ≤ 5925) :
    s ∈ binaryHalvesThrough2558 ∨ s ∈ additionalHalves := by
  have hCheck :
      (sixLargeAtTwentyBinaryHalfIndices.filter fun x => decide (x ≤ 5925)).all
        (fun x => decide (x ∈ binaryHalvesThrough2558 ∨ x ∈ additionalHalves)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hCheck s
    (List.mem_filter.mpr ⟨hs, decide_eq_true hMax⟩))

private theorem additional_half_prime_odd {s : ℕ} (hs : s ∈ additionalHalves) :
    s.Prime ∧ Odd s := by
  simp only [additionalHalves, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by decide⟩

private def prefixBinaryCell (p : ℕ) : Bool :=
  decide (5 < p) && (if p % 4 = 1 then additionalHalves.all (earlyBinaryCell p) else true)

private theorem not_dvd_of_binary_cell {s p : ℕ}
    (hCheck : prefixBinaryCell p = true) (hs : s ∈ additionalHalves) (hp : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  obtain ⟨hsPrime, hsOdd⟩ := additional_half_prime_odd hs
  have hpMin : 5 < p := of_decide_eq_true (Bool.and_eq_true_iff.mp hCheck).1
  have hList := (Bool.and_eq_true_iff.mp hCheck).2
  have hm4 : (2 * s) % 4 = 2 := by
    have hOdd := Nat.odd_iff.mp hsOdd
    omega
  intro hDvd
  have hRaw := hDvd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed hp hpMin hsPrime hsOdd hRaw
  have h4 := Nat.dvd_iff_mod_eq_zero.mp ((dvd_mul_right 4 s).trans hOrder)
  have hpMod : p % 4 = 1 := by omega
  rw [if_pos hpMod] at hList
  have hCell := List.all_eq_true.mp hList s hs
  rw [earlyBinaryCell, if_pos (Nat.dvd_iff_mod_eq_zero.mp hOrder)] at hCell
  exact (of_decide_eq_true hCell) (Nat.dvd_iff_mod_eq_zero.mp hRaw)

private theorem far_checked : farNinePrimeList.all prefixBinaryCell = true := by
  decide +kernel

private def prefixBinaryTreeCheck : CoreTree → Bool
  | .leaf values => values.all prefixBinaryCell
  | .branch _ _ left right => prefixBinaryTreeCheck left && prefixBinaryTreeCheck right

private theorem cell_of_tree {tree : CoreTree} (hCheck : prefixBinaryTreeCheck tree = true)
    {p : ℕ} (hp : p ∈ tree.toList) : prefixBinaryCell p = true := by
  induction tree with
  | leaf values => exact List.all_eq_true.mp hCheck p hp
  | branch size pivot left right ihLeft ihRight =>
    obtain ⟨hLeft, hRight⟩ := Bool.and_eq_true_iff.mp hCheck
    rcases List.mem_append.mp hp with hMem | hMem
    · exact ihLeft hLeft hMem
    · exact ihRight hRight hMem

private theorem checked_branch {size pivot : ℕ} {left right : CoreTree}
    (hLeft : prefixBinaryTreeCheck left = true) (hRight : prefixBinaryTreeCheck right = true) :
    prefixBinaryTreeCheck (.branch size pivot left right) = true :=
  Bool.and_eq_true_iff.mpr ⟨hLeft, hRight⟩

private theorem near_checked_part1 : prefixBinaryTreeCheck nearNinePrimeTreePart1 = true := by
  decide +kernel

private theorem near_checked_part2 : prefixBinaryTreeCheck nearNinePrimeTreePart2 = true := by
  decide +kernel

private theorem near_checked_part3 : prefixBinaryTreeCheck nearNinePrimeTreePart3 = true := by
  decide +kernel

private theorem near_checked_part4 : prefixBinaryTreeCheck nearNinePrimeTreePart4 = true := by
  decide +kernel

private theorem near_checked_part5 : prefixBinaryTreeCheck nearNinePrimeTreePart5 = true := by
  decide +kernel

private theorem near_checked_part6 : prefixBinaryTreeCheck nearNinePrimeTreePart6 = true := by
  decide +kernel

private theorem near_checked_part7 : prefixBinaryTreeCheck nearNinePrimeTreePart7 = true := by
  decide +kernel

private theorem near_checked_part8 : prefixBinaryTreeCheck nearNinePrimeTreePart8 = true := by
  decide +kernel

private theorem near_checked : prefixBinaryTreeCheck nearNinePrimeTree = true :=
  @checked_branch 7150 52976280099104918601852716301048997 _ _
    (@checked_branch 3575 155584290694644343131942246416383 _ _
      (@checked_branch 1787 555744822012244173745307767807 _ _
        near_checked_part1 near_checked_part2)
      (@checked_branch 1788 3919552781254213051187031355534927 _ _
        near_checked_part3 near_checked_part4))
    (@checked_branch 3575 2759365161742270170970266233944408063 _ _
      (@checked_branch 1787 439898402831351004766838391299663251 _ _
        near_checked_part5 near_checked_part6)
      (@checked_branch 1788 12820296468332833691689467445196020543 _ _
        near_checked_part7 near_checked_part8))

private theorem close_checked : ∀ p ∈ closePrimes, prefixBinaryCell p = true := by
  decide +kernel

/-- The far prefix avoids the binary seed throughout the small half-index catalog. -/
theorem far_prefix_prime_not_dvd_binary_through_11850 {p s : ℕ}
    (hCat : p ∈ farNinePrimeList) (hs : s ∈ sixLargeAtTwentyBinaryHalfIndices)
    (hMax : s ≤ 5925) (hp : p.Prime) : ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  rcases half_mem_cases hs hMax with hOld | hNew
  · exact far_prefix_prime_not_dvd_binary_below_2764 hCat hOld hp
  · exact not_dvd_of_binary_cell (List.all_eq_true.mp far_checked p hCat) hNew hp

/-- The close prime and the first-nine catalog avoid the binary seed
throughout the small half-index catalog. -/
theorem near_prefix_prime_not_dvd_binary_through_11850 {p s : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList)
    (hs : s ∈ sixLargeAtTwentyBinaryHalfIndices) (hMax : s ≤ 5925)
    (hp : p.Prime) : ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  rcases half_mem_cases hs hMax with hOld | hNew
  · exact near_prefix_prime_not_dvd_binary_below_2764 hCat hOld hp
  · exact not_dvd_of_binary_cell
      (hCat.elim (close_checked p) (cell_of_tree near_checked)) hNew hp

#print axioms far_prefix_prime_not_dvd_binary_through_11850
#print axioms near_prefix_prime_not_dvd_binary_through_11850

end OMA.Erdos1052Z11PrefixBinaryChecksThrough11850
