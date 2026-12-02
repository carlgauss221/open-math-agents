import Erdos1052Z11NearTwoBinaryTwoNonseedExclusionAtTwenty
import Erdos1052Z11FarTwoBinaryTwoNonseedExclusionAtTwenty
import Erdos1052Z11Core45SixLargeSeedCases

namespace OMA.Erdos1052Z11TwoNonseedsForceThreeBinaryAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11NearTwoBinaryTwoNonseedExclusionAtTwenty
  (core45_near_two_binary_two_nonseed_impossible_at_twenty)
open OMA.Erdos1052Z11FarTwoBinaryTwoNonseedExclusionAtTwenty
  (core45_far_two_binary_two_nonseed_impossible_at_twenty)

/-- Two large nonseeds force three large binary factors and one large
eleven factor in either exterior profile. -/
theorem core45_two_large_nonseeds_force_three_binary_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 2 → B.card = 3 ∧ E.card = 1 := by
  intro P T G m e B E N hCount hG hN
  have hNo : B.card ≠ 2 := by
    intro hB
    by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcD⟩ := hClose
      exact core45_near_two_binary_two_nonseed_impossible_at_twenty h hS hm4 he4 hb hCore
        hc hcD hCount hG hB hN
    · exact core45_far_two_binary_two_nonseed_impossible_at_twenty h hS hm4 he4 hb hCore
        (fun c hc hd => hClose ⟨c, hc, hd⟩) hCount hG hB hN
  have hCases := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  omega

#print axioms core45_two_large_nonseeds_force_three_binary_at_twenty

end OMA.Erdos1052Z11TwoNonseedsForceThreeBinaryAtTwenty
