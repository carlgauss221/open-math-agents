import Erdos1052Z11ShortSeedHeavySuccessorKernel

namespace OMA.Erdos1052Z11ShortSeedHeavySuccessorKernel

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem small_seed_heavy_slice_0_08 :
    (((List.range' 90 60).drop (8 * 5)).take 5).all
      (smallSeedSuccessorCheck 57541523965341613) = true := by
  decide +kernel

theorem small_seed_heavy_slice_0_09 :
    (((List.range' 90 60).drop (9 * 5)).take 5).all
      (smallSeedSuccessorCheck 57541523965341613) = true := by
  decide +kernel

theorem small_seed_heavy_slice_0_10 :
    (((List.range' 90 60).drop (10 * 5)).take 5).all
      (smallSeedSuccessorCheck 57541523965341613) = true := by
  decide +kernel

theorem small_seed_heavy_slice_0_11 :
    (((List.range' 90 60).drop (11 * 5)).take 5).all
      (smallSeedSuccessorCheck 57541523965341613) = true := by
  decide +kernel

end OMA.Erdos1052Z11ShortSeedHeavySuccessorKernel
