import Erdos1052Z11NearFifthDenominatorFirstNear
import Erdos1052Z11NearFifthDenominatorFirstFarther
import Erdos1052Z11NearFifthDenominatorSecondNear
import Erdos1052Z11NearFifthDenominatorSecondFarther

namespace OMA.Erdos1052Z11NearFifthDenominatorTraversal

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

/-- Each of the four profiles has a checked witness at every fifth prefix. -/
theorem near_fifth_denominator_profiles_checked {b c : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    NearFifthDenominatorProfileCheck b c := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact near_fifth_denominator_first_near_checked
  · exact near_fifth_denominator_first_farther_checked
  · exact near_fifth_denominator_second_near_checked
  · exact near_fifth_denominator_second_farther_checked

end OMA.Erdos1052Z11NearFifthDenominatorTraversal
