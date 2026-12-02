import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverageTrees

namespace OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private theorem cover_55547_56547 : remainingHalfIndexCover 55547 1000 = true := by
  decide +kernel

private theorem cover_56547_57547 : remainingHalfIndexCover 56547 1000 = true := by
  decide +kernel

private theorem cover_57547_58547 : remainingHalfIndexCover 57547 1000 = true := by
  decide +kernel

private theorem cover_58547_59547 : remainingHalfIndexCover 58547 1000 = true := by
  decide +kernel

private theorem cover_59547_60547 : remainingHalfIndexCover 59547 1000 = true := by
  decide +kernel

private theorem cover_60547_61547 : remainingHalfIndexCover 60547 1000 = true := by
  decide +kernel

private theorem cover_61547_62547 : remainingHalfIndexCover 61547 1000 = true := by
  decide +kernel

private theorem cover_62547_62634 : remainingHalfIndexCover 62547 87 = true := by
  decide +kernel

private theorem cover_55547_57547 : remainingHalfIndexCover 55547 2000 = true :=
  remaining_half_index_cover_join (start := 55547) (left := 1000) (right := 1000)
    (middle := 56547) (length := 2000) rfl rfl cover_55547_56547 cover_56547_57547

private theorem cover_57547_59547 : remainingHalfIndexCover 57547 2000 = true :=
  remaining_half_index_cover_join (start := 57547) (left := 1000) (right := 1000)
    (middle := 58547) (length := 2000) rfl rfl cover_57547_58547 cover_58547_59547

private theorem cover_55547_59547 : remainingHalfIndexCover 55547 4000 = true :=
  remaining_half_index_cover_join (start := 55547) (left := 2000) (right := 2000)
    (middle := 57547) (length := 4000) rfl rfl cover_55547_57547 cover_57547_59547

private theorem cover_59547_61547 : remainingHalfIndexCover 59547 2000 = true :=
  remaining_half_index_cover_join (start := 59547) (left := 1000) (right := 1000)
    (middle := 60547) (length := 2000) rfl rfl cover_59547_60547 cover_60547_61547

private theorem cover_61547_62634 : remainingHalfIndexCover 61547 1087 = true :=
  remaining_half_index_cover_join (start := 61547) (left := 1000) (right := 87)
    (middle := 62547) (length := 1087) rfl rfl cover_61547_62547 cover_62547_62634

private theorem cover_59547_62634 : remainingHalfIndexCover 59547 3087 = true :=
  remaining_half_index_cover_join (start := 59547) (left := 2000) (right := 1087)
    (middle := 61547) (length := 3087) rfl rfl cover_59547_61547 cover_61547_62634

theorem remaining_half_index_cover_part07 : remainingHalfIndexCover 55547 7087 = true :=
  remaining_half_index_cover_join (start := 55547) (left := 4000) (right := 3087)
    (middle := 59547) (length := 7087) rfl rfl cover_55547_59547 cover_59547_62634

#print axioms remaining_half_index_cover_part07

end OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage
