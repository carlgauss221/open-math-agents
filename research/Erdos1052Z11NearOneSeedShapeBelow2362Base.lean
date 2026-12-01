import Erdos1052Z11SeedProductOrderBelow2362
import Erdos1052Z11NearOneSeedShapeThrough1726Base
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearOneSeedShapeBelow2362

open OMA.Erdos1052Z11NearOneSeedShapeThrough1726 (nearOneSeedProducts)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11SeedProductOrderBelow2362 (seedProductListCheck)
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3
  nearNinePrimeTreePart4 nearNinePrimeTreePart5 nearNinePrimeTreePart6
  nearNinePrimeTreePart7 nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData

/-- The slices follow the eight subtrees of the original near catalog. -/
def nearOneSeedParts : List (List ℕ) :=
  [nearNinePrimeTreePart1.toList, nearNinePrimeTreePart2.toList, nearNinePrimeTreePart3.toList,
    nearNinePrimeTreePart4.toList, nearNinePrimeTreePart5.toList, nearNinePrimeTreePart6.toList,
    nearNinePrimeTreePart7.toList, nearNinePrimeTreePart8.toList]

theorem flatten_near_one_seed_parts : nearOneSeedParts.flatten =
    OMA.Erdos1052Z11NearNineCatalogData.nearNinePrimeList := by
  simp only [nearOneSeedParts, List.flatten_cons, List.flatten_nil,
    List.append_nil, OMA.Erdos1052Z11NearNineCatalogData.nearNinePrimeList,
    OMA.Erdos1052Z11NearNineCatalogData.nearNinePrimeTree, CoreTree.toList, List.append_assoc]

/-- Check all permitted support products of an exterior parent. -/
def nearOneSeedParentCheck (d : ℕ) : Bool := seedProductListCheck (nearOneSeedProducts d)

/-- Check a contiguous slice of one subtree without repeating index lookup per parent. -/
def nearOneSeedPartRangeCheck (part start count : ℕ) : Bool :=
  ((nearOneSeedParts[part]!).drop start |>.take count).all nearOneSeedParentCheck

private theorem take_add_eq {α : Type} (xs : List α) (n m : ℕ) :
    xs.take (n + m) = xs.take n ++ (xs.drop n).take m := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs => simp [Nat.succ_add, ih]

theorem near_one_seed_part_range_check_append {part start n m : ℕ}
    (hFirst : nearOneSeedPartRangeCheck part start n = true)
    (hSecond : nearOneSeedPartRangeCheck part (start + n) m = true) :
    nearOneSeedPartRangeCheck part start (n + m) = true := by
  unfold nearOneSeedPartRangeCheck at *
  rw [take_add_eq, List.all_append, List.drop_drop, hFirst, hSecond]
  rfl

theorem near_one_seed_part_checked {i n : ℕ}
    (hSize : nearOneSeedParts[i]!.length = n)
    (h : nearOneSeedPartRangeCheck i 0 n = true) :
    nearOneSeedParts[i]!.all nearOneSeedParentCheck = true := by
  simpa only [nearOneSeedPartRangeCheck, List.drop_zero, ← hSize, List.take_length] using h

end OMA.Erdos1052Z11NearOneSeedShapeBelow2362
