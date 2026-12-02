import Erdos1052Z11NearElevenSmallDivisorBlocks
import Erdos1052Z11NearBinarySmallDivisorCheck
import Erdos1052Z11NearBinaryPrimeWindowCheck

namespace OMA.Erdos1052Z11NineExtendedBinaryDivisorData

open OMA.Erdos1052Z11NearBinarySmallDivisorCheck (binarySmallDivisorRowCheck)
open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexPass)

/-- Check a divisor of the normalized binary seed and the primality of its half-index. -/
def extendedBinaryRowCheck (row : ℕ × ℕ) : Bool :=
  binarySmallDivisorRowCheck row && nearBinaryPrimeIndexPass row.1

end OMA.Erdos1052Z11NineExtendedBinaryDivisorData
