import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverageTrees

namespace OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private theorem cover_27547_28547 : remainingHalfIndexCover 27547 1000 = true := by
  decide +kernel

private theorem cover_28547_29547 : remainingHalfIndexCover 28547 1000 = true := by
  decide +kernel

private theorem cover_29547_30547 : remainingHalfIndexCover 29547 1000 = true := by
  decide +kernel

private theorem cover_30547_31547 : remainingHalfIndexCover 30547 1000 = true := by
  decide +kernel

private theorem cover_31547_32547 : remainingHalfIndexCover 31547 1000 = true := by
  decide +kernel

private theorem cover_32547_33547 : remainingHalfIndexCover 32547 1000 = true := by
  decide +kernel

private theorem cover_33547_34547 : remainingHalfIndexCover 33547 1000 = true := by
  decide +kernel

private theorem cover_28547_30547 : remainingHalfIndexCover 28547 2000 = true :=
  remaining_half_index_cover_join (start := 28547) (left := 1000) (right := 1000)
    (middle := 29547) (length := 2000) rfl rfl cover_28547_29547 cover_29547_30547

private theorem cover_27547_30547 : remainingHalfIndexCover 27547 3000 = true :=
  remaining_half_index_cover_join (start := 27547) (left := 1000) (right := 2000)
    (middle := 28547) (length := 3000) rfl rfl cover_27547_28547 cover_28547_30547

private theorem cover_30547_32547 : remainingHalfIndexCover 30547 2000 = true :=
  remaining_half_index_cover_join (start := 30547) (left := 1000) (right := 1000)
    (middle := 31547) (length := 2000) rfl rfl cover_30547_31547 cover_31547_32547

private theorem cover_32547_34547 : remainingHalfIndexCover 32547 2000 = true :=
  remaining_half_index_cover_join (start := 32547) (left := 1000) (right := 1000)
    (middle := 33547) (length := 2000) rfl rfl cover_32547_33547 cover_33547_34547

private theorem cover_30547_34547 : remainingHalfIndexCover 30547 4000 = true :=
  remaining_half_index_cover_join (start := 30547) (left := 2000) (right := 2000)
    (middle := 32547) (length := 4000) rfl rfl cover_30547_32547 cover_32547_34547

theorem remaining_half_index_cover_part03 : remainingHalfIndexCover 27547 7000 = true :=
  remaining_half_index_cover_join (start := 27547) (left := 3000) (right := 4000)
    (middle := 30547) (length := 7000) rfl rfl cover_27547_30547 cover_30547_34547

#print axioms remaining_half_index_cover_part03

end OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage
