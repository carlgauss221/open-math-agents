import Erdos1052Z11EightLargeProfilesAtTwenty
import Erdos1052Z11EightLargeElevenPowerBound
import Erdos1052Z11EightLargeElevenExponentConstants

namespace OMA.Erdos1052Z11EightLargeElevenCapsAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11EightLargeProfilesAtTwenty (core45_eight_large_profiles_at_twenty)
open OMA.Erdos1052Z11EightLargeElevenPowerBound (core45_eight_large_eleven_power_bound_of_card)
open OMA.Erdos1052Z11EightLargeElevenExponentConstants
  (eightLargeElevenCap eleven_exponent_le_of_eight_large)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

/-- With exactly eight large exteriors at twenty, the number of large
factors of the normalized eleven seed bounds the eleven exponent. -/
theorem core45_eight_large_eleven_caps_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 8 → T.card = 20 ∧ S.card = 12 ∧
      1 ≤ E.card ∧ E.card ≤ 5 ∧ e ≤ eightLargeElevenCap true E.card ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → e ≤ eightLargeElevenCap false E.card) := by
  intro P T S G e E hCount hG
  obtain ⟨hT, hSize, _, _, hELo, hEHi, _, _, hNearProd, hFarProd⟩ :=
    core45_eight_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hG
  change 1 ≤ E.card at hELo
  change E.card ≤ 5 at hEHi
  refine ⟨hT, hSize, hELo, hEHi, ?_, ?_⟩
  · have hPow := core45_eight_large_eleven_power_bound_of_card
      (M := 10 ^ 361) (L := 2047 * 10 ^ 555)
      h hS hm4 he4 hb hCore hG hELo hNearProd (by decide +kernel)
    exact eleven_exponent_le_of_eight_large true he4 hELo hEHi hPow
  · intro hAbsent
    have hPow := core45_eight_large_eleven_power_bound_of_card
      (M := 10 ^ 355) (L := 2047 * 10 ^ 549)
      h hS hm4 he4 hb hCore hG hELo (hFarProd hAbsent) (by decide +kernel)
    exact eleven_exponent_le_of_eight_large false he4 hELo hEHi hPow

#print axioms core45_eight_large_eleven_caps_at_twenty

end OMA.Erdos1052Z11EightLargeElevenCapsAtTwenty
