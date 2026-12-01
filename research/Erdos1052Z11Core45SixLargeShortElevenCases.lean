import Erdos1052Z11Core45SixLargeFewNonseedsElevenLowerBound
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds

namespace OMA.Erdos1052Z11Core45SixLargeShortElevenCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyElevenLowerBound (core45_six_large_at_twenty_eleven_ge_838)
open OMA.Erdos1052Z11Core45SixLargeFewNonseedsElevenLowerBound (core45_six_large_eleven_ge_1138_of_few_nonseeds)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11Core45SixLargeIndexCases (core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve
  (elevenSurvivors far_sixteen_eleven_half_index_survivors)
open OMA.Erdos1052Z11SmallSeedDivisorsAt503And2591 (core45_eleven_half_ne_503)
open OMA.Erdos1052Z11ElevenHalf521Obstruction (core45_eleven_half_ne_521)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)

set_option maxRecDepth 14000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1500

/-- At the six-large frontier, the eleven exponents below 1138 have
three large nonseeds and lie in a four-element list. -/
theorem core45_six_large_short_eleven_cases {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → e < 1138 →
      B.card = 2 ∧ E.card = 1 ∧ N.card = 3 ∧ (e = 838 ∨ e = 842 ∨ e = 898 ∨ e = 914) := by
  intro P T G m e B E N hCount hG heHi
  have hN : ¬ N.card ≤ 2 := fun hSmall =>
    heHi.not_ge (core45_six_large_eleven_ge_1138_of_few_nonseeds h hS hm4 he4 hb hCore hCount hG hSmall)
  have hSplit : B.card = 2 ∧ E.card = 1 ∧ N.card = 3 := by
    rcases core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG with
      hCase | hCase | hCase | hCase
    · have hCard : N.card = 1 := hCase.2.2
      exact (hN (by omega)).elim
    · have hCard : N.card = 2 := hCase.2.2
      exact (hN (by omega)).elim
    · have hCard : N.card = 2 := hCase.2.2
      exact (hN (by omega)).elim
    · exact hCase
  obtain ⟨hB, hE, hNCard⟩ := hSplit
  refine ⟨hB, hE, hNCard, ?_⟩
  have heLo : 838 ≤ e := core45_six_large_at_twenty_eleven_ge_838 h hS hm4 he4 hb hCore hCount hG
  have htPrime : (e / 2).Prime :=
    (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).2.2.2 hE
  change e % 4 = 2 at he4
  have hId : 2 * (e / 2) = e := by omega
  have hSurvive : e / 2 ∈ elevenSurvivors := by
    rcases far_sixteen_eleven_half_index_survivors htPrime (by omega : 419 ≤ e / 2) (by omega) with
      hMem | ⟨d, hD, hDHi, hDvd⟩
    · exact hMem
    · rw [hId] at hDvd
      exact ((core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hD
        (hDHi.trans (by decide +kernel))).2 hDvd).elim
  have hShort : e / 2 ∈ elevenSurvivors.filter (fun t => 419 ≤ t ∧ t < 569) :=
    Finset.mem_filter.mpr ⟨hSurvive, by omega⟩
  rw [show elevenSurvivors.filter (fun t => 419 ≤ t ∧ t < 569) =
    ({419, 421, 449, 457, 503, 521} : Finset ℕ) by decide +kernel] at hShort
  simp only [Finset.mem_insert, Finset.mem_singleton] at hShort
  have ht503 : e / 2 ≠ 503 := core45_eleven_half_ne_503 h hS hm4 he4 hb hCore
  have ht521 : e / 2 ≠ 521 := core45_eleven_half_ne_521 h hS hm4 he4 hb hCore
  omega

#print axioms core45_six_large_short_eleven_cases

end OMA.Erdos1052Z11Core45SixLargeShortElevenCases
