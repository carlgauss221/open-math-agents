import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverageTrees

namespace OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private theorem cover_20547_21547 : remainingHalfIndexCover 20547 1000 = true := by
  decide +kernel

private theorem cover_21547_22547 : remainingHalfIndexCover 21547 1000 = true := by
  decide +kernel

private theorem cover_22547_23547 : remainingHalfIndexCover 22547 1000 = true := by
  decide +kernel

private theorem cover_23547_24547 : remainingHalfIndexCover 23547 1000 = true := by
  decide +kernel

private theorem cover_24547_25547 : remainingHalfIndexCover 24547 1000 = true := by
  decide +kernel

private theorem cover_25547_26547 : remainingHalfIndexCover 25547 1000 = true := by
  decide +kernel

private theorem cover_26547_27547 : remainingHalfIndexCover 26547 1000 = true := by
  decide +kernel

private theorem cover_21547_23547 : remainingHalfIndexCover 21547 2000 = true :=
  remaining_half_index_cover_join (start := 21547) (left := 1000) (right := 1000)
    (middle := 22547) (length := 2000) rfl rfl cover_21547_22547 cover_22547_23547

private theorem cover_20547_23547 : remainingHalfIndexCover 20547 3000 = true :=
  remaining_half_index_cover_join (start := 20547) (left := 1000) (right := 2000)
    (middle := 21547) (length := 3000) rfl rfl cover_20547_21547 cover_21547_23547

private theorem cover_23547_25547 : remainingHalfIndexCover 23547 2000 = true :=
  remaining_half_index_cover_join (start := 23547) (left := 1000) (right := 1000)
    (middle := 24547) (length := 2000) rfl rfl cover_23547_24547 cover_24547_25547

private theorem cover_25547_27547 : remainingHalfIndexCover 25547 2000 = true :=
  remaining_half_index_cover_join (start := 25547) (left := 1000) (right := 1000)
    (middle := 26547) (length := 2000) rfl rfl cover_25547_26547 cover_26547_27547

private theorem cover_23547_27547 : remainingHalfIndexCover 23547 4000 = true :=
  remaining_half_index_cover_join (start := 23547) (left := 2000) (right := 2000)
    (middle := 25547) (length := 4000) rfl rfl cover_23547_25547 cover_25547_27547

theorem remaining_half_index_cover_part02 : remainingHalfIndexCover 20547 7000 = true :=
  remaining_half_index_cover_join (start := 20547) (left := 3000) (right := 4000)
    (middle := 23547) (length := 7000) rfl rfl cover_20547_23547 cover_23547_27547

#print axioms remaining_half_index_cover_part02

end OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage
