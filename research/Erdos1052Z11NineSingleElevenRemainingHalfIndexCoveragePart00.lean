import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverageTrees

namespace OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private theorem cover_6547_7547 : remainingHalfIndexCover 6547 1000 = true := by
  decide +kernel

private theorem cover_7547_8547 : remainingHalfIndexCover 7547 1000 = true := by
  decide +kernel

private theorem cover_8547_9547 : remainingHalfIndexCover 8547 1000 = true := by
  decide +kernel

private theorem cover_9547_10547 : remainingHalfIndexCover 9547 1000 = true := by
  decide +kernel

private theorem cover_10547_11547 : remainingHalfIndexCover 10547 1000 = true := by
  decide +kernel

private theorem cover_11547_12547 : remainingHalfIndexCover 11547 1000 = true := by
  decide +kernel

private theorem cover_12547_13547 : remainingHalfIndexCover 12547 1000 = true := by
  decide +kernel

private theorem cover_7547_9547 : remainingHalfIndexCover 7547 2000 = true :=
  remaining_half_index_cover_join (start := 7547) (left := 1000) (right := 1000)
    (middle := 8547) (length := 2000) rfl rfl cover_7547_8547 cover_8547_9547

private theorem cover_6547_9547 : remainingHalfIndexCover 6547 3000 = true :=
  remaining_half_index_cover_join (start := 6547) (left := 1000) (right := 2000)
    (middle := 7547) (length := 3000) rfl rfl cover_6547_7547 cover_7547_9547

private theorem cover_9547_11547 : remainingHalfIndexCover 9547 2000 = true :=
  remaining_half_index_cover_join (start := 9547) (left := 1000) (right := 1000)
    (middle := 10547) (length := 2000) rfl rfl cover_9547_10547 cover_10547_11547

private theorem cover_11547_13547 : remainingHalfIndexCover 11547 2000 = true :=
  remaining_half_index_cover_join (start := 11547) (left := 1000) (right := 1000)
    (middle := 12547) (length := 2000) rfl rfl cover_11547_12547 cover_12547_13547

private theorem cover_9547_13547 : remainingHalfIndexCover 9547 4000 = true :=
  remaining_half_index_cover_join (start := 9547) (left := 2000) (right := 2000)
    (middle := 11547) (length := 4000) rfl rfl cover_9547_11547 cover_11547_13547

theorem remaining_half_index_cover_part00 : remainingHalfIndexCover 6547 7000 = true :=
  remaining_half_index_cover_join (start := 6547) (left := 3000) (right := 4000)
    (middle := 9547) (length := 7000) rfl rfl cover_6547_9547 cover_9547_13547

#print axioms remaining_half_index_cover_part00

end OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage
