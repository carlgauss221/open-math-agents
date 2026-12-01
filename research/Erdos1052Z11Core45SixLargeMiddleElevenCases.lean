import Erdos1052Z11Core45SixLargeFewNonseedsAtLeast1198
import Erdos1052Z11Core45SixLargeShortElevenCases
import Erdos1052Z11FarSixLargeElevenLowerBound

namespace OMA.Erdos1052Z11Core45SixLargeMiddleElevenCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11Core45SixLargeIndexCases (core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11Core45SixLargeFewNonseedsAtLeast1198 (core45_six_large_eleven_ge_1198_of_few_nonseeds)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve
  (elevenSurvivors far_sixteen_eleven_half_index_survivors)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500

/-- At most twenty exterior primes and exactly six large ones allow only
the eleven exponent 1138 in the interval from 1138 to 1198. -/
theorem core45_six_large_middle_eleven_cases {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → 1138 ≤ e → e < 1198 →
      B.card = 2 ∧ E.card = 1 ∧ N.card = 3 ∧ e = 1138 := by
  intro P T G m e B E N hCount hG heLo heHi
  have hN : ¬ N.card ≤ 2 := fun hSmall =>
    heHi.not_ge (core45_six_large_eleven_ge_1198_of_few_nonseeds h hS hm4 he4 hb hCore hCount hG hSmall)
  have hSplit : B.card = 2 ∧ E.card = 1 ∧ N.card = 3 := by
    rcases core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG with
      hCase | hCase | hCase | hCase
    · exact (hN (show N.card ≤ 2 from hCase.2.2.le.trans (by decide))).elim
    · exact (hN hCase.2.2.le).elim
    · exact (hN hCase.2.2.le).elim
    · exact hCase
  obtain ⟨hB, hE, hNonseed⟩ := hSplit
  refine ⟨hB, hE, hNonseed, ?_⟩
  have htPrime : (e / 2).Prime :=
    (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).2.2.2 hE
  change e % 4 = 2 at he4
  have heEq : 2 * (e / 2) = e := by omega
  have htMem : e / 2 ∈ elevenSurvivors := by
    rcases far_sixteen_eleven_half_index_survivors htPrime (by omega : 419 ≤ e / 2) (by omega) with
      ht | ⟨d, hd, hdHi, hdDvd⟩
    · exact ht
    · rw [heEq] at hdDvd
      exact ((core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
        (hdHi.trans (by decide +kernel))).2 hdDvd).elim
  have hWindow : e / 2 ∈ elevenSurvivors.filter (fun t => 569 ≤ t ∧ t < 599) :=
    Finset.mem_filter.mpr ⟨htMem, by omega⟩
  rw [show elevenSurvivors.filter (fun t => 569 ≤ t ∧ t < 599) = ({569, 587} : Finset ℕ) by
    decide +kernel] at hWindow
  have heOther : e ≠ 1174 := by
    intro he
    have hNo := (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore
      (d := 381977981701) (by decide) (by decide +kernel)).2
    change ¬ 381977981701 ∣ (1 + 11 ^ e) / 122 at hNo
    rw [he] at hNo
    exact hNo (by decide +kernel)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hWindow
  omega

/-- In a distant profile this leaves just the exponent 1138 below 1198. -/
theorem core45_far_six_large_middle_eleven_cases {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → e < 1198 → B.card = 2 ∧ E.card = 1 ∧ N.card = 3 ∧ e = 1138 := by
  intro P T G m e B E N hCount hG heHi
  have heLo := OMA.Erdos1052Z11FarSixLargeElevenLowerBound.core45_far_six_large_eleven_ge_1138
    h hS hm4 he4 hb hCore hAbsent hCount hG
  exact core45_six_large_middle_eleven_cases h hS hm4 he4 hb hCore hCount hG heLo heHi

#print axioms core45_six_large_middle_eleven_cases
#print axioms core45_far_six_large_middle_eleven_cases

end OMA.Erdos1052Z11Core45SixLargeMiddleElevenCases
