import Erdos1052Z11NearLastSmallSeedRowCheck

namespace OMA.Erdos1052Z11NearLastSmallHighPowers

open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)

set_option maxRecDepth 23000
set_option maxHeartbeats 10000000

theorem near_last_small_high_powers_first_farther :
    ∀ j ∈ Finset.Icc 25 42,
      nearLastSmallSeedRows 57541523965341613 40509232342592651263 j = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallHighPowers
