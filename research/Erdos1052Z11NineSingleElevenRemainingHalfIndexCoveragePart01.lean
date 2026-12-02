import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverageTrees

namespace OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private theorem cover_13547_14547 : remainingHalfIndexCover 13547 1000 = true := by
  decide +kernel

private theorem cover_14547_15547 : remainingHalfIndexCover 14547 1000 = true := by
  decide +kernel

private theorem cover_15547_16547 : remainingHalfIndexCover 15547 1000 = true := by
  decide +kernel

private theorem cover_16547_17547 : remainingHalfIndexCover 16547 1000 = true := by
  decide +kernel

private theorem cover_17547_18547 : remainingHalfIndexCover 17547 1000 = true := by
  decide +kernel

private theorem cover_18547_19547 : remainingHalfIndexCover 18547 1000 = true := by
  decide +kernel

private theorem cover_19547_20547 : remainingHalfIndexCover 19547 1000 = true := by
  decide +kernel

private theorem cover_14547_16547 : remainingHalfIndexCover 14547 2000 = true :=
  remaining_half_index_cover_join (start := 14547) (left := 1000) (right := 1000)
    (middle := 15547) (length := 2000) rfl rfl cover_14547_15547 cover_15547_16547

private theorem cover_13547_16547 : remainingHalfIndexCover 13547 3000 = true :=
  remaining_half_index_cover_join (start := 13547) (left := 1000) (right := 2000)
    (middle := 14547) (length := 3000) rfl rfl cover_13547_14547 cover_14547_16547

private theorem cover_16547_18547 : remainingHalfIndexCover 16547 2000 = true :=
  remaining_half_index_cover_join (start := 16547) (left := 1000) (right := 1000)
    (middle := 17547) (length := 2000) rfl rfl cover_16547_17547 cover_17547_18547

private theorem cover_18547_20547 : remainingHalfIndexCover 18547 2000 = true :=
  remaining_half_index_cover_join (start := 18547) (left := 1000) (right := 1000)
    (middle := 19547) (length := 2000) rfl rfl cover_18547_19547 cover_19547_20547

private theorem cover_16547_20547 : remainingHalfIndexCover 16547 4000 = true :=
  remaining_half_index_cover_join (start := 16547) (left := 2000) (right := 2000)
    (middle := 18547) (length := 4000) rfl rfl cover_16547_18547 cover_18547_20547

theorem remaining_half_index_cover_part01 : remainingHalfIndexCover 13547 7000 = true :=
  remaining_half_index_cover_join (start := 13547) (left := 3000) (right := 4000)
    (middle := 16547) (length := 7000) rfl rfl cover_13547_16547 cover_16547_20547

#print axioms remaining_half_index_cover_part01

end OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage
