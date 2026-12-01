import Erdos1052Z11FullBinaryPrefixData
import Erdos1052Z11FiveLargeBinaryHalfIndexSieve
import Erdos1052Z11FastPrimeCheck20538

namespace OMA.Erdos1052Z11FullBinaryPrefixExclusion

open OMA.Erdos1052Z11FastPrimeCheck20538 (fastPrimeCheck)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySurvivors9751)

set_option maxRecDepth 26000
set_option maxHeartbeats 12000000

theorem lower_index_data :
    ∀ s ∈ binarySurvivors9751,
      1382 ≤ s ∧ s < 20538 ∧ s % 2 = 1 ∧ fastPrimeCheck s = true ∧ s ∣ binarySeedIndexProduct :=
  by decide +kernel

#print axioms lower_index_data

end OMA.Erdos1052Z11FullBinaryPrefixExclusion
