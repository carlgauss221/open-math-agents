import Erdos1052Z11Core45CoarseSmallLargeCountExponents
import Erdos1052Z11SevenLargeBinaryCapsAtTwenty
import Erdos1052Z11EightLargeBinaryCapsAllEleven
import Erdos1052Z11NineTenLargeBinaryCapsAllEleven
import Erdos1052Z11NineTenLargeElevenCapsAtTwenty

namespace OMA.Erdos1052Z11Core45ExponentsAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45CoarseSmallLargeCountExponents
  (core45_binary_le_of_at_most_six_large_at_twenty core45_eleven_le_of_at_most_eight_large_at_twenty)
open OMA.Erdos1052Z11SevenLargeBinaryCapsAtTwenty (core45_seven_large_binary_caps_at_twenty)
open OMA.Erdos1052Z11EightLargeBinaryCapsAllEleven (core45_eight_large_binary_le_at_twenty)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty (core45_nine_ten_large_eleven_le_at_twenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

/-- With at most twenty exterior primes, both exponents have uniform bounds.
When both close primes are absent, both bounds improve. -/
theorem core45_exponents_le_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 20 → m ≤ 394346 ∧ e ≤ 915218 ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → m ≤ 376626 ∧ e ≤ 874222) := by
  intro P T m e hCount
  let G := T.filter (fun p => 10 ^ 45 < p)
  by_cases hG : 9 ≤ G.card
  · obtain ⟨hm, hmFar⟩ := core45_nine_ten_large_binary_le_at_twenty
      h hS hm4 he4 hb hCore hCount hG
    obtain ⟨he, heFar⟩ := core45_nine_ten_large_eleven_le_at_twenty
      h hS hm4 he4 hb hCore hCount hG
    change m ≤ (if G.card = 9 then 213670 else 394346) at hm
    change e ≤ (if G.card = 9 then 497446 else 915218) at he
    change (∀ c ∈ closePrimes, ¬ c ∣ n) → m ≤ (if G.card = 9 then 204882 else 376626) at hmFar
    change (∀ c ∈ closePrimes, ¬ c ∣ n) → e ≤ (if G.card = 9 then 477098 else 874222) at heFar
    exact ⟨hm.trans (by split <;> decide), he.trans (by split <;> decide),
      fun hAbsent => ⟨(hmFar hAbsent).trans (by split <;> decide), (heFar hAbsent).trans (by split <;> decide)⟩⟩
  have he : e ≤ 550000 := core45_eleven_le_of_at_most_eight_large_at_twenty
    h hS hm4 he4 hb hCore hCount (show G.card ≤ 8 by omega)
  have hm : m ≤ 376626 := by
    by_cases hEight : G.card = 8
    · have hmEight := (core45_eight_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hEight).1
      exact hmEight.trans (by decide)
    by_cases hSeven : G.card = 7
    · have hmSeven := (core45_seven_large_binary_caps_at_twenty h hS hm4 he4 hb hCore hCount hSeven).1
      exact hmSeven.trans (by decide)
    have hmSix := core45_binary_le_of_at_most_six_large_at_twenty
      h hS hm4 he4 hb hCore hCount (show G.card ≤ 6 by omega)
    exact hmSix.trans (by decide)
  exact ⟨hm.trans (by decide), he.trans (by decide), fun _ => ⟨hm, he.trans (by decide)⟩⟩

#print axioms core45_exponents_le_at_twenty

end OMA.Erdos1052Z11Core45ExponentsAtTwenty
