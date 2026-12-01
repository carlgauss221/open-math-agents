import Erdos1052Z11SixLargeSupportThrough1294
import Erdos1052Z11Core45SixLargeIndexCases
import Erdos1052Z11FarSixLargeMiddleElevenLowerBound
import Erdos1052Z11FarSixLargeSmallBinaryWeight
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds

namespace OMA.Erdos1052Z11FarSixLargeTwentyElevenThrough1294

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45SixLargeIndexCases (core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11FarSixLargeMiddleElevenLowerBound (core45_far_six_large_eleven_ge_1198)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight (core45_far_six_large_small_binary_weight_le_1278)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve
  (elevenSurvivors far_sixteen_eleven_half_index_survivors)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11ElevenHalf613Obstruction (core45_eleven_half_ne_613)
open OMA.Erdos1052Z11ElevenHalf641Obstruction (core45_eleven_half_ne_641)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_at_twenty)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11SixLargeSupportThrough1294 (core45_three_large_nonseeds_of_weight_budget_through1294)

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 5000

/-- With six large exteriors the middle window gives just two exponents. -/
theorem core45_six_large_twenty_eleven_cases_1198_to_1574 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 6 → 1198 ≤ e → e < 1574 → e = 1214 ∨ e = 1294 := by
  intro P T G e hCount hG heLo heHi
  change e % 4 = 2 at he4
  have he : 2 * (e / 2) = e := by omega
  have htPrime : (e / 2).Prime := by
    rcases (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).2.2.1 with
      hPrime | h191 | h193
    · exact hPrime.2
    · change e / 2 = 191 ^ 2 at h191
      simp only [show (191 : ℕ) ^ 2 = 36481 from by decide] at h191
      omega
    · change e / 2 = 193 ^ 2 at h193
      simp only [show (193 : ℕ) ^ 2 = 37249 from by decide] at h193
      omega
  have hKeep : e / 2 ∈ elevenSurvivors := by
    rcases far_sixteen_eleven_half_index_survivors htPrime (by omega) (by omega) with hMem | hSmall
    · exact hMem
    · obtain ⟨d, hd, hdHi, hdDvd⟩ := hSmall
      rw [he] at hdDvd
      exact ((core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
        (hdHi.trans (by decide +kernel))).2 hdDvd).elim
  have hWindow : e / 2 ∈ elevenSurvivors.filter (fun t => 599 ≤ t ∧ t < 787) :=
    Finset.mem_filter.mpr ⟨hKeep, by omega⟩
  rw [show elevenSurvivors.filter (fun t => 599 ≤ t ∧ t < 787) =
      ({607,613,641,647} : Finset ℕ) by decide +kernel] at hWindow
  have h613 : e / 2 ≠ 613 := core45_eleven_half_ne_613 h hS hm4 he4 hb hCore
  have h641 : e / 2 ≠ 641 := core45_eleven_half_ne_641 h hS hm4 he4 hb hCore
  simp only [Finset.mem_insert, Finset.mem_singleton] at hWindow
  omega

/-- In a distant profile, exactly six large exteriors with eleven exponent
below 1574 have two binary seed primes, one eleven seed prime and three others. -/
theorem core45_far_six_large_twenty_eleven_cases_below1574 {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → e < 1574 →
      (e = 1214 ∨ e = 1294) ∧ B.card = 2 ∧ E.card = 1 ∧ N.card = 3 := by
  intro P T G m e B E N hCount hG heHi
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  have heLo := core45_far_six_large_eleven_ge_1198 h hS hm4 he4 hb hCore hAbsent hCount hG
  have hEWindow := core45_six_large_twenty_eleven_cases_1198_to_1574
    h hS hm4 he4 hb hCore hCount hG heLo heHi
  have hmLo : 5314 ≤ m := by
    have : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    omega
  have hCases := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hNHi : N.card ≤ 3 := by
    rcases hCases with hCase | hCase | hCase | hCase <;> omega
  have hN : N.Nonempty := (core45_nonseed_at_twenty h hS hm4 he4 hb hCore hCount).1
  have hNSmall : 1 ≤ N.card := Finset.card_pos.mpr hN
  have hSWeight : (∑ p ∈ S, w p) ≤ 1278 :=
    core45_far_six_large_small_binary_weight_le_1278 h hS hm4 he4 hb hCore hAbsent hCount hG
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hVal
  have hBudget : m ≤ 1662 + ∑ p ∈ N, w p := by omega
  have hThree : N.card = 3 :=
    core45_three_large_nonseeds_of_weight_budget_through1294 (M := 1662)
      h hS hm4 he4 hb hCore (Or.inr hEWindow) (by decide) (by change 1662 + 3598 ≤ m; omega)
      hN hNHi hBudget
  refine ⟨hEWindow, ?_⟩
  rcases hCases with hCase | hCase | hCase | hCase
  · omega
  · omega
  · omega
  · exact hCase

#print axioms core45_six_large_twenty_eleven_cases_1198_to_1574
#print axioms core45_far_six_large_twenty_eleven_cases_below1574

end OMA.Erdos1052Z11FarSixLargeTwentyElevenThrough1294
