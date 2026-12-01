import Erdos1052Z11ShortSeedHeavySuccessorKernel

namespace OMA.Erdos1052Z11ShortSeedHeavySuccessorKernel

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem small_seed_heavy_slice_0_04 :
    (((List.range' 90 60).drop (4 * 5)).take 5).all
      (smallSeedSuccessorCheck 57541523965341613) = true := by
  decide +kernel

theorem small_seed_heavy_slice_0_05 :
    (((List.range' 90 60).drop (5 * 5)).take 5).all
      (smallSeedSuccessorCheck 57541523965341613) = true := by
  decide +kernel

theorem small_seed_heavy_slice_0_06 :
    (((List.range' 90 60).drop (6 * 5)).take 5).all
      (smallSeedSuccessorCheck 57541523965341613) = true := by
  decide +kernel

theorem small_seed_heavy_slice_0_07 :
    (((List.range' 90 60).drop (7 * 5)).take 5).all
      (smallSeedSuccessorCheck 57541523965341613) = true := by
  decide +kernel

end OMA.Erdos1052Z11ShortSeedHeavySuccessorKernel
