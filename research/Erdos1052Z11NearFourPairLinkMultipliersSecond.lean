import Erdos1052Z11NearFourPairLinkMultipliersSecondPart0
import Erdos1052Z11NearFourPairLinkMultipliersSecondPart1

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

private theorem second_r_blocks_cover :
    secondRParentBlock 0 ++ secondRParentBlock 1 ++ secondRParentBlock 2 ++ secondRParentBlock 3 =
      nearLinkEarlierValues := by decide +kernel

theorem second_r_checked : nearLinkRCheck 57541523968855453 = true := by
  change ((secondRCoreCandidates ++ nearLinkEarlierValues.flatMap secondRAttachedParts).all
    secondRCheckPart) = true
  have h0 := second_r_block_0
  have h1 := second_r_block_1
  have h2 := second_r_block_2
  have h3 := second_r_block_3
  unfold secondRBlockCheck at h0 h1 h2 h3
  rw [← second_r_blocks_cover]
  simp only [List.flatMap_append, List.all_append, second_r_core_checked,
    h0, h1, h2, h3, Bool.and_self]

end OMA.Erdos1052Z11NearFourPairLinkChecks
