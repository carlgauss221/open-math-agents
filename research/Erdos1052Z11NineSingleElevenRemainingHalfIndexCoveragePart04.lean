import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverageTrees

namespace OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private theorem cover_34547_35547 : remainingHalfIndexCover 34547 1000 = true := by
  decide +kernel

private theorem cover_35547_36547 : remainingHalfIndexCover 35547 1000 = true := by
  decide +kernel

private theorem cover_36547_37547 : remainingHalfIndexCover 36547 1000 = true := by
  decide +kernel

private theorem cover_37547_38547 : remainingHalfIndexCover 37547 1000 = true := by
  decide +kernel

private theorem cover_38547_39547 : remainingHalfIndexCover 38547 1000 = true := by
  decide +kernel

private theorem cover_39547_40547 : remainingHalfIndexCover 39547 1000 = true := by
  decide +kernel

private theorem cover_40547_41547 : remainingHalfIndexCover 40547 1000 = true := by
  decide +kernel

private theorem cover_35547_37547 : remainingHalfIndexCover 35547 2000 = true :=
  remaining_half_index_cover_join (start := 35547) (left := 1000) (right := 1000)
    (middle := 36547) (length := 2000) rfl rfl cover_35547_36547 cover_36547_37547

private theorem cover_34547_37547 : remainingHalfIndexCover 34547 3000 = true :=
  remaining_half_index_cover_join (start := 34547) (left := 1000) (right := 2000)
    (middle := 35547) (length := 3000) rfl rfl cover_34547_35547 cover_35547_37547

private theorem cover_37547_39547 : remainingHalfIndexCover 37547 2000 = true :=
  remaining_half_index_cover_join (start := 37547) (left := 1000) (right := 1000)
    (middle := 38547) (length := 2000) rfl rfl cover_37547_38547 cover_38547_39547

private theorem cover_39547_41547 : remainingHalfIndexCover 39547 2000 = true :=
  remaining_half_index_cover_join (start := 39547) (left := 1000) (right := 1000)
    (middle := 40547) (length := 2000) rfl rfl cover_39547_40547 cover_40547_41547

private theorem cover_37547_41547 : remainingHalfIndexCover 37547 4000 = true :=
  remaining_half_index_cover_join (start := 37547) (left := 2000) (right := 2000)
    (middle := 39547) (length := 4000) rfl rfl cover_37547_39547 cover_39547_41547

theorem remaining_half_index_cover_part04 : remainingHalfIndexCover 34547 7000 = true :=
  remaining_half_index_cover_join (start := 34547) (left := 3000) (right := 4000)
    (middle := 37547) (length := 7000) rfl rfl cover_34547_37547 cover_37547_41547

#print axioms remaining_half_index_cover_part04

end OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage
