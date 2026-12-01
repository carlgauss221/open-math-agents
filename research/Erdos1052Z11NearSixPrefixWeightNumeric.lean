import Erdos1052Z11NearSixPrefixWeightCheck
import Erdos1052Z11NearSixPrefixWeightProfile0
import Erdos1052Z11NearSixPrefixWeightProfile1
import Erdos1052Z11NearSixPrefixWeightProfile2
import Erdos1052Z11NearSixPrefixWeightProfile3

namespace OMA.Erdos1052Z11NearSixPrefixWeight

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446 (nearHighHeadKeys nearHighHeadRows)

theorem near_six_prefix_heads_checked {b c p : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearHighHeadKeys b c) :
    (nearHighHeadRows b c p).all (nearSixPrefixHeadCheck b c) = true := by
  have hbCases : b = 57541523965341613 ∨ b = 57541523968855453 :=
    (by decide +kernel : ∀ k ∈ partners, k = 57541523965341613 ∨ k = 57541523968855453) b hb
  have hcCases : c = 25364273089539473407 ∨ c = 40509232342592651263 :=
    (by decide +kernel : ∀ k ∈ closePrimes, k = 25364273089539473407 ∨ k = 40509232342592651263) c hc
  rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl
  · exact six_prefix_profile_checked_0 hp
  · exact six_prefix_profile_checked_1 hp
  · exact six_prefix_profile_checked_2 hp
  · exact six_prefix_profile_checked_3 hp

#print axioms near_six_prefix_heads_checked

end OMA.Erdos1052Z11NearSixPrefixWeight
