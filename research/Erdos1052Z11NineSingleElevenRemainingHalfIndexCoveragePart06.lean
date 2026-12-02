import Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverageTrees

namespace OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private theorem cover_48547_49547 : remainingHalfIndexCover 48547 1000 = true := by
  decide +kernel

private theorem cover_49547_50547 : remainingHalfIndexCover 49547 1000 = true := by
  decide +kernel

private theorem cover_50547_51547 : remainingHalfIndexCover 50547 1000 = true := by
  decide +kernel

private theorem cover_51547_52547 : remainingHalfIndexCover 51547 1000 = true := by
  decide +kernel

private theorem cover_52547_53547 : remainingHalfIndexCover 52547 1000 = true := by
  decide +kernel

private theorem cover_53547_54547 : remainingHalfIndexCover 53547 1000 = true := by
  decide +kernel

private theorem cover_54547_55547 : remainingHalfIndexCover 54547 1000 = true := by
  decide +kernel

private theorem cover_49547_51547 : remainingHalfIndexCover 49547 2000 = true :=
  remaining_half_index_cover_join (start := 49547) (left := 1000) (right := 1000)
    (middle := 50547) (length := 2000) rfl rfl cover_49547_50547 cover_50547_51547

private theorem cover_48547_51547 : remainingHalfIndexCover 48547 3000 = true :=
  remaining_half_index_cover_join (start := 48547) (left := 1000) (right := 2000)
    (middle := 49547) (length := 3000) rfl rfl cover_48547_49547 cover_49547_51547

private theorem cover_51547_53547 : remainingHalfIndexCover 51547 2000 = true :=
  remaining_half_index_cover_join (start := 51547) (left := 1000) (right := 1000)
    (middle := 52547) (length := 2000) rfl rfl cover_51547_52547 cover_52547_53547

private theorem cover_53547_55547 : remainingHalfIndexCover 53547 2000 = true :=
  remaining_half_index_cover_join (start := 53547) (left := 1000) (right := 1000)
    (middle := 54547) (length := 2000) rfl rfl cover_53547_54547 cover_54547_55547

private theorem cover_51547_55547 : remainingHalfIndexCover 51547 4000 = true :=
  remaining_half_index_cover_join (start := 51547) (left := 2000) (right := 2000)
    (middle := 53547) (length := 4000) rfl rfl cover_51547_53547 cover_53547_55547

theorem remaining_half_index_cover_part06 : remainingHalfIndexCover 48547 7000 = true :=
  remaining_half_index_cover_join (start := 48547) (left := 3000) (right := 4000)
    (middle := 51547) (length := 7000) rfl rfl cover_48547_51547 cover_51547_55547

#print axioms remaining_half_index_cover_part06

end OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndexCoverage
