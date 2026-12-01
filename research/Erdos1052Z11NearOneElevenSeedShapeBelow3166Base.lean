import Erdos1052Z11ElevenSeedProductOrderBelow3166
import Erdos1052Z11NearOneSeedShapeBelow2362Base
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3166

open OMA.Erdos1052Z11NearOneSeedShapeBelow2362 (nearOneSeedParts)
open OMA.Erdos1052Z11NearOneSeedShapeThrough1726 (nearOneSeedProducts)
open private take_add_eq from Erdos1052Z11NearOneSeedShapeBelow2362Base

def nearOneSeedParentCheckBelow3166 (d : ℕ) : Bool :=
  elevenSeedProductListCheckBelow3166 (nearOneSeedProducts d)

def nearOneSeedPartRangeCheckBelow3166 (part start count : ℕ) : Bool :=
  ((nearOneSeedParts[part]!).drop start |>.take count).all nearOneSeedParentCheckBelow3166

theorem near_one_seed_part_range_append_below_3166 {part start n m : ℕ}
    (hTake : nearOneSeedPartRangeCheckBelow3166 part start n = true)
    (hDrop : nearOneSeedPartRangeCheckBelow3166 part (start + n) m = true) :
    nearOneSeedPartRangeCheckBelow3166 part start (n + m) = true := by
  unfold nearOneSeedPartRangeCheckBelow3166 at *
  rw [take_add_eq, List.all_append, List.drop_drop, hTake, hDrop]
  rfl

theorem near_one_seed_part_checked_below_3166 {i n : ℕ}
    (hSize : nearOneSeedParts[i]!.length = n)
    (h : nearOneSeedPartRangeCheckBelow3166 i 0 n = true) :
    nearOneSeedParts[i]!.all nearOneSeedParentCheckBelow3166 = true := by
  simpa only [nearOneSeedPartRangeCheckBelow3166, List.drop_zero, ← hSize, List.take_length] using h

end OMA.Erdos1052Z11ElevenSeedShapesBelow3166
