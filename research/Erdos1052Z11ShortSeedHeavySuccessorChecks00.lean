import Erdos1052Z11ShortSeedHeavySuccessorKernel

namespace OMA.Erdos1052Z11ShortSeedHeavySuccessorKernel

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem small_seed_heavy_slice_0_00 :
    (((List.range' 90 60).drop (0 * 5)).take 5).all
      (smallSeedSuccessorCheck 57541523965341613) = true := by
  decide +kernel

theorem small_seed_heavy_slice_0_01 :
    (((List.range' 90 60).drop (1 * 5)).take 5).all
      (smallSeedSuccessorCheck 57541523965341613) = true := by
  decide +kernel

theorem small_seed_heavy_slice_0_02 :
    (((List.range' 90 60).drop (2 * 5)).take 5).all
      (smallSeedSuccessorCheck 57541523965341613) = true := by
  decide +kernel

theorem small_seed_heavy_slice_0_03 :
    (((List.range' 90 60).drop (3 * 5)).take 5).all
      (smallSeedSuccessorCheck 57541523965341613) = true := by
  decide +kernel

end OMA.Erdos1052Z11ShortSeedHeavySuccessorKernel
