import Erdos1052Z11NearLastSmallHighPowersFirstNear
import Erdos1052Z11NearLastSmallHighPowersFirstFarther
import Erdos1052Z11NearLastSmallHighPowersSecondNear
import Erdos1052Z11NearLastSmallHighPowersSecondFarther

namespace OMA.Erdos1052Z11NearLastSmallHighPowers

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)

theorem near_last_small_high_powers_checked {b c j : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hjLo : 25 ≤ j) (hjHi : j ≤ 42) :
    nearLastSmallSeedRows b c j = true := by
  have hB := (by decide +kernel : ∀ b ∈ partners,
    b = 57541523965341613 ∨ b = 57541523968855453) b hb
  have hC := (by decide +kernel : ∀ c ∈ closePrimes,
    c = 25364273089539473407 ∨ c = 40509232342592651263) c hc
  have hj := Finset.mem_Icc.mpr ⟨hjLo, hjHi⟩
  rcases hB with rfl | rfl <;> rcases hC with rfl | rfl
  · exact near_last_small_high_powers_first_near j hj
  · exact near_last_small_high_powers_first_farther j hj
  · exact near_last_small_high_powers_second_near j hj
  · exact near_last_small_high_powers_second_farther j hj

#print axioms near_last_small_high_powers_checked

end OMA.Erdos1052Z11NearLastSmallHighPowers
