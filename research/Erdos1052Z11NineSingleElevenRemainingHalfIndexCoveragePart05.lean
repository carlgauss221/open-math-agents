import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverageTrees

namespace OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private theorem cover_41547_42547 : remainingHalfIndexCover 41547 1000 = true := by
  decide +kernel

private theorem cover_42547_43547 : remainingHalfIndexCover 42547 1000 = true := by
  decide +kernel

private theorem cover_43547_44547 : remainingHalfIndexCover 43547 1000 = true := by
  decide +kernel

private theorem cover_44547_45547 : remainingHalfIndexCover 44547 1000 = true := by
  decide +kernel

private theorem cover_45547_46547 : remainingHalfIndexCover 45547 1000 = true := by
  decide +kernel

private theorem cover_46547_47547 : remainingHalfIndexCover 46547 1000 = true := by
  decide +kernel

private theorem cover_47547_48547 : remainingHalfIndexCover 47547 1000 = true := by
  decide +kernel

private theorem cover_42547_44547 : remainingHalfIndexCover 42547 2000 = true :=
  remaining_half_index_cover_join (start := 42547) (left := 1000) (right := 1000)
    (middle := 43547) (length := 2000) rfl rfl cover_42547_43547 cover_43547_44547

private theorem cover_41547_44547 : remainingHalfIndexCover 41547 3000 = true :=
  remaining_half_index_cover_join (start := 41547) (left := 1000) (right := 2000)
    (middle := 42547) (length := 3000) rfl rfl cover_41547_42547 cover_42547_44547

private theorem cover_44547_46547 : remainingHalfIndexCover 44547 2000 = true :=
  remaining_half_index_cover_join (start := 44547) (left := 1000) (right := 1000)
    (middle := 45547) (length := 2000) rfl rfl cover_44547_45547 cover_45547_46547

private theorem cover_46547_48547 : remainingHalfIndexCover 46547 2000 = true :=
  remaining_half_index_cover_join (start := 46547) (left := 1000) (right := 1000)
    (middle := 47547) (length := 2000) rfl rfl cover_46547_47547 cover_47547_48547

private theorem cover_44547_48547 : remainingHalfIndexCover 44547 4000 = true :=
  remaining_half_index_cover_join (start := 44547) (left := 2000) (right := 2000)
    (middle := 46547) (length := 4000) rfl rfl cover_44547_46547 cover_46547_48547

theorem remaining_half_index_cover_part05 : remainingHalfIndexCover 41547 7000 = true :=
  remaining_half_index_cover_join (start := 41547) (left := 3000) (right := 4000)
    (middle := 44547) (length := 7000) rfl rfl cover_41547_44547 cover_44547_48547

#print axioms remaining_half_index_cover_part05

end OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage
