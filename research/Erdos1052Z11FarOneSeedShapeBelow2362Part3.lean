import Erdos1052Z11FarOneSeedShapeBelow2362SmallBlocks

namespace OMA.Erdos1052Z11FarOneSeedShapeBelow2362

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 12000

private def parents_8 := oneExteriorParentBlocks[8]!

private theorem parent_block_8_checked : oneSeedParentBlockCheck oneExteriorParentBlocks[8]! = true :=
  one_parent_check_take_drop (parents := parents_8) (n := 6) (by decide +kernel)
    (one_parent_check_take_drop (parents := (parents_8.drop 6)) (n := 6) (by decide +kernel)
      (one_parent_check_take_drop (parents := ((parents_8.drop 6).drop 6)) (n := 6) (by decide +kernel) (by decide +kernel)))

private def parents_9 := oneExteriorParentBlocks[9]!

private theorem parent_block_9_checked : oneSeedParentBlockCheck oneExteriorParentBlocks[9]! = true :=
  one_parent_check_take_drop (parents := parents_9) (n := 6) (by decide +kernel)
    (one_parent_check_take_drop (parents := (parents_9.drop 6)) (n := 6) (by decide +kernel)
      (one_parent_check_take_drop (parents := ((parents_9.drop 6).drop 6)) (n := 6) (by decide +kernel) (by decide +kernel)))

private def parents_10 := oneExteriorParentBlocks[10]!

private theorem parent_block_10_checked : oneSeedParentBlockCheck oneExteriorParentBlocks[10]! = true :=
  one_parent_check_take_drop (parents := parents_10) (n := 6) (by decide +kernel)
    (one_parent_check_take_drop (parents := (parents_10.drop 6)) (n := 6) (by decide +kernel)
      (one_parent_check_take_drop (parents := ((parents_10.drop 6).drop 6)) (n := 6) (by decide +kernel) (by decide +kernel)))

private def parents_11 := oneExteriorParentBlocks[11]!

private theorem parent_block_11_checked : oneSeedParentBlockCheck oneExteriorParentBlocks[11]! = true :=
  one_parent_check_take_drop (parents := parents_11) (n := 6) (by decide +kernel)
    (one_parent_check_take_drop (parents := (parents_11.drop 6)) (n := 6) (by decide +kernel)
      (one_parent_check_take_drop (parents := ((parents_11.drop 6).drop 6)) (n := 6) (by decide +kernel) (by decide +kernel)))

theorem one_seed_parent_blocks_3 {i : ℕ} (hLo : 8 ≤ i) (hHi : i < 12) :
    oneSeedParentBlockCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact parent_block_8_checked
  · exact parent_block_9_checked
  · exact parent_block_10_checked
  · exact parent_block_11_checked

end OMA.Erdos1052Z11FarOneSeedShapeBelow2362
