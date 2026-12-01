import Erdos1052Z11FarHighBinarySeedCounts
import Erdos1052Z11FarCompositeElevenLargeSupport
import Erdos1052Z11FarEighteenElevenHalfCases
import Erdos1052Z11FarSevenLargeBinaryBound
import Erdos1052Z11HigherBinaryHalfIndices

namespace OMA.Erdos1052Z11FarHighBinaryProfiles

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarHighBinarySeedCounts (core45_far_large_seed_counts_of_48494_le)
open OMA.Erdos1052Z11FarCompositeElevenLargeSupport (core45_far_composite_eleven_large_support)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_far_eighteen_eleven_half_cases)
open OMA.Erdos1052Z11FarSevenLargeBinaryBound (core45_far_m_lt_104218_at_seven_large)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

/-- The higher binary window has two binary seed primes, one eleven seed prime,
four large nonseeds, and prime half-indices for both seeds. -/
theorem core45_far_high_binary_counts_and_prime_halves {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 48494 ≤ m →
      B.card = 2 ∧ E.card = 1 ∧ N.card = 4 ∧ (m / 2).Prime ∧ (e / 2).Prime := by
  intro P T G m e B E N hCount hm
  obtain ⟨hB, hE, hN⟩ := core45_far_large_seed_counts_of_48494_le h hS hm4 he4 hb hCore hAbsent hCount hm
  change E.card = 1 at hE
  have hmHi : m < 104218 := core45_far_m_lt_104218_at_seven_large h hS hm4 he4 hb hCore hAbsent hCount
  have hsCases := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).2
  change (m / 2).Prime ∨ 12530018 ≤ m at hsCases
  refine ⟨hB, hE, hN, hsCases.resolve_right (by omega), ?_⟩
  have htCases := (core45_far_eighteen_eleven_half_cases h hS hm4 he4 hb hCore hAbsent hCount).2
  rcases htCases with htPrime | htComposite
  · exact htPrime
  have hMore := (core45_far_composite_eleven_large_support h hS hm4 he4 hb hCore hAbsent hCount htComposite).1
  change 2 ≤ E.card at hMore
  omega

#print axioms core45_far_high_binary_counts_and_prime_halves

end OMA.Erdos1052Z11FarHighBinaryProfiles
