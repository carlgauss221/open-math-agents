import Erdos1052Z11NearTenthProfileCheck
import Erdos1052Z11NearTenthCoreCatalog

namespace OMA.Erdos1052Z11NearTenthCheckedCore

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearTenthProfileCheck (NearTenthCoreWindowCovers)
open OMA.Erdos1052Z11NearTenthCoreCatalog (near_tenth_core_window_mem)

/-- Each of the four profiles uses an exhaustive core-only candidate tree. -/
theorem near_tenth_core_window_covers {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    NearTenthCoreWindowCovers b c := by
  intro z a j lo hi F hzPrime hzLo hzHi hF hCard haPos haHi hj hShape hLo hHi
  exact near_tenth_core_window_mem hb hc hzPrime hzLo hzHi hF hCard haPos haHi hj hShape hLo hHi

#print axioms near_tenth_core_window_covers

end OMA.Erdos1052Z11NearTenthCheckedCore
