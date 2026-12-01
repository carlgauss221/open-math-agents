import Erdos1052Z11FarOneSeedShapeBelow2362SmallBlocks

namespace OMA.Erdos1052Z11FarOneSeedShapeBelow2362

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 12000

private def parents_4 := oneExteriorParentBlocks[4]!

private theorem parent_block_4_checked : oneSeedParentBlockCheck oneExteriorParentBlocks[4]! = true :=
  one_parent_check_take_drop (parents := parents_4) (n := 6) (by decide +kernel)
    (one_parent_check_take_drop (parents := (parents_4.drop 6)) (n := 6) (by decide +kernel)
      (one_parent_check_take_drop (parents := ((parents_4.drop 6).drop 6)) (n := 6) (by decide +kernel) (by decide +kernel)))

private def parents_5 := oneExteriorParentBlocks[5]!

private theorem parent_block_5_checked : oneSeedParentBlockCheck oneExteriorParentBlocks[5]! = true :=
  one_parent_check_take_drop (parents := parents_5) (n := 6) (by decide +kernel)
    (one_parent_check_take_drop (parents := (parents_5.drop 6)) (n := 6) (by decide +kernel)
      (one_parent_check_take_drop (parents := ((parents_5.drop 6).drop 6)) (n := 6) (by decide +kernel) (by decide +kernel)))

private def parents_6 := oneExteriorParentBlocks[6]!

private theorem parent_block_6_checked : oneSeedParentBlockCheck oneExteriorParentBlocks[6]! = true :=
  one_parent_check_take_drop (parents := parents_6) (n := 6) (by decide +kernel)
    (one_parent_check_take_drop (parents := (parents_6.drop 6)) (n := 6) (by decide +kernel)
      (one_parent_check_take_drop (parents := ((parents_6.drop 6).drop 6)) (n := 6) (by decide +kernel) (by decide +kernel)))

private def parents_7 := oneExteriorParentBlocks[7]!

private theorem parent_block_7_checked : oneSeedParentBlockCheck oneExteriorParentBlocks[7]! = true :=
  one_parent_check_take_drop (parents := parents_7) (n := 6) (by decide +kernel)
    (one_parent_check_take_drop (parents := (parents_7.drop 6)) (n := 6) (by decide +kernel)
      (one_parent_check_take_drop (parents := ((parents_7.drop 6).drop 6)) (n := 6) (by decide +kernel) (by decide +kernel)))

theorem one_seed_parent_blocks_2 {i : ℕ} (hLo : 4 ≤ i) (hHi : i < 8) :
    oneSeedParentBlockCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact parent_block_4_checked
  · exact parent_block_5_checked
  · exact parent_block_6_checked
  · exact parent_block_7_checked

end OMA.Erdos1052Z11FarOneSeedShapeBelow2362
