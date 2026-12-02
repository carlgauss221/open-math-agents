import Erdos1052Z11NearElevenSmallDivisorBlocks
import Erdos1052Z11NearElevenSmallDivisorCheck
import Erdos1052Z11NearElevenWidePrimeIndexCheck

namespace OMA.Erdos1052Z11NineExtendedElevenDivisorData

open OMA.Erdos1052Z11NearElevenSmallDivisorCheck (elevenSmallDivisorRowCheck)
open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeIndexPass)

/-- Check a divisor of the normalized eleven seed and the primality of its half-index. -/
def extendedElevenRowCheck (row : ℕ × ℕ) : Bool :=
  elevenSmallDivisorRowCheck row && nearElevenWidePrimeIndexPass row.1

end OMA.Erdos1052Z11NineExtendedElevenDivisorData
