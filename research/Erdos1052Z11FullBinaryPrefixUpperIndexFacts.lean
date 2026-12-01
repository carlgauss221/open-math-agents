import Erdos1052Z11FullBinaryPrefixData
import Erdos1052Z11BinaryHalfIndexSurvivors14203
import Erdos1052Z11FastPrimeCheck20538

namespace OMA.Erdos1052Z11FullBinaryPrefixExclusion

open OMA.Erdos1052Z11FastPrimeCheck20538 (fastPrimeCheck)
open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve (additionalBinarySurvivors14203)

set_option maxRecDepth 26000
set_option maxHeartbeats 12000000

theorem upper_index_data :
    ∀ s ∈ additionalBinarySurvivors14203,
      1382 ≤ s ∧ s < 20538 ∧ s % 2 = 1 ∧ fastPrimeCheck s = true ∧ s ∣ binarySeedIndexProduct :=
  by decide +kernel

#print axioms upper_index_data

end OMA.Erdos1052Z11FullBinaryPrefixExclusion
