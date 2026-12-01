import Erdos1052Z11SeedProductOrderAt2894
import Erdos1052Z11NearOneSeedShapeBelow2362Base
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeedShapesAt2894

open OMA.Erdos1052Z11NearOneSeedShapeBelow2362 (nearOneSeedParts)
open OMA.Erdos1052Z11NearOneSeedShapeThrough1726 (nearOneSeedProducts)
open private take_add_eq from Erdos1052Z11NearOneSeedShapeBelow2362Base

def nearOneSeedParentCheckAt2894 (d : ℕ) : Bool :=
  seedProductListCheckAt2894 false (nearOneSeedProducts d)

def nearOneSeedPartRangeCheckAt2894 (part start count : ℕ) : Bool :=
  ((nearOneSeedParts[part]!).drop start |>.take count).all nearOneSeedParentCheckAt2894

theorem near_one_seed_part_range_append_at_2894 {part start n m : ℕ}
    (hTake : nearOneSeedPartRangeCheckAt2894 part start n = true)
    (hDrop : nearOneSeedPartRangeCheckAt2894 part (start + n) m = true) :
    nearOneSeedPartRangeCheckAt2894 part start (n + m) = true := by
  unfold nearOneSeedPartRangeCheckAt2894 at *
  rw [take_add_eq, List.all_append, List.drop_drop, hTake, hDrop]
  rfl

theorem near_one_seed_part_checked_at_2894 {i n : ℕ}
    (hSize : nearOneSeedParts[i]!.length = n)
    (h : nearOneSeedPartRangeCheckAt2894 i 0 n = true) :
    nearOneSeedParts[i]!.all nearOneSeedParentCheckAt2894 = true := by
  simpa only [nearOneSeedPartRangeCheckAt2894, List.drop_zero, ← hSize, List.take_length] using h

end OMA.Erdos1052Z11SeedShapesAt2894
