import Erdos1052Z11NearExactTwelveEighthWindowsVerifiedFirstNear
import Erdos1052Z11NearExactTwelveEighthWindowsVerifiedFirstFarther
import Erdos1052Z11NearExactTwelveEighthWindowsVerifiedSecondNear
import Erdos1052Z11NearExactTwelveEighthWindowsVerifiedSecondFarther
import Erdos1052Z11NearExactTwelveEighthWindowData

namespace OMA.Erdos1052Z11NearExactTwelveEighthWindowChecks

open OMA.Erdos1052Z11NearExactTwelveEighthTraversal (eighthWindowBlocks)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

theorem eighth_windows_verified {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    EighthWindowsVerified b c (eighthWindowBlocks b c) := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact firstNearWindowsVerified
  · exact firstFartherWindowsVerified
  · exact secondNearWindowsVerified
  · exact secondFartherWindowsVerified

end OMA.Erdos1052Z11NearExactTwelveEighthWindowChecks
