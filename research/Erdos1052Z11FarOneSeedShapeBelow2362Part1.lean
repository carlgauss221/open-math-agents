import Erdos1052Z11FarOneSeedShapeBelow2362SmallBlocks

namespace OMA.Erdos1052Z11FarOneSeedShapeBelow2362

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 12000

private def parents_0 := oneExteriorParentBlocks[0]!

private theorem parent_block_0_checked : oneSeedParentBlockCheck oneExteriorParentBlocks[0]! = true :=
  one_parent_check_take_drop (parents := parents_0) (n := 6) (by decide +kernel)
    (one_parent_check_take_drop (parents := (parents_0.drop 6)) (n := 6) (by decide +kernel)
      (one_parent_check_take_drop (parents := ((parents_0.drop 6).drop 6)) (n := 6) (by decide +kernel) (by decide +kernel)))

private def parents_1 := oneExteriorParentBlocks[1]!

private theorem parent_block_1_checked : oneSeedParentBlockCheck oneExteriorParentBlocks[1]! = true :=
  one_parent_check_take_drop (parents := parents_1) (n := 6) (by decide +kernel)
    (one_parent_check_take_drop (parents := (parents_1.drop 6)) (n := 6) (by decide +kernel)
      (one_parent_check_take_drop (parents := ((parents_1.drop 6).drop 6)) (n := 6) (by decide +kernel) (by decide +kernel)))

private def parents_2 := oneExteriorParentBlocks[2]!

private theorem parent_block_2_checked : oneSeedParentBlockCheck oneExteriorParentBlocks[2]! = true :=
  one_parent_check_take_drop (parents := parents_2) (n := 6) (by decide +kernel)
    (one_parent_check_take_drop (parents := (parents_2.drop 6)) (n := 6) (by decide +kernel)
      (one_parent_check_take_drop (parents := ((parents_2.drop 6).drop 6)) (n := 6) (by decide +kernel) (by decide +kernel)))

private def parents_3 := oneExteriorParentBlocks[3]!

private theorem parent_block_3_checked : oneSeedParentBlockCheck oneExteriorParentBlocks[3]! = true :=
  one_parent_check_take_drop (parents := parents_3) (n := 6) (by decide +kernel)
    (one_parent_check_take_drop (parents := (parents_3.drop 6)) (n := 6) (by decide +kernel)
      (one_parent_check_take_drop (parents := ((parents_3.drop 6).drop 6)) (n := 6) (by decide +kernel) (by decide +kernel)))

theorem one_seed_parent_blocks_1 {i : ℕ} (hLo : 0 ≤ i) (hHi : i < 4) :
    oneSeedParentBlockCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact parent_block_0_checked
  · exact parent_block_1_checked
  · exact parent_block_2_checked
  · exact parent_block_3_checked

end OMA.Erdos1052Z11FarOneSeedShapeBelow2362
