import Erdos1052Z11SeedProductOrderBelow2764
import Erdos1052Z11NearOneSeedShapeBelow2362Base
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearOneSeedShapeBelow2764

open OMA.Erdos1052Z11NearOneSeedShapeThrough1726 (nearOneSeedProducts)
open OMA.Erdos1052Z11NearOneSeedShapeBelow2362 (nearOneSeedParts)
open OMA.Erdos1052Z11SeedProductOrderBelow2764 (seedProductListCheck)
open private take_add_eq from Erdos1052Z11NearOneSeedShapeBelow2362Base

/-- Check the additional seeds against the permitted support products of a parent. -/
def nearOneSeedParentCheck (d : ℕ) : Bool := seedProductListCheck (nearOneSeedProducts d)

/-- Apply the additional seed check to a slice of a certified catalog part. -/
def nearOneSeedPartRangeCheck (part start count : ℕ) : Bool :=
  ((nearOneSeedParts[part]!).drop start |>.take count).all nearOneSeedParentCheck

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

end OMA.Erdos1052Z11NearOneSeedShapeBelow2764
