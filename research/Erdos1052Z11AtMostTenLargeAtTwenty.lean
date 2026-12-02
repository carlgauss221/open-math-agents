import Erdos1052Z11NearSmallProductOfSevenLarge
import Erdos1052Z11FarTenSmallOfSevenLarge
import Erdos1052Z11SevenLargeBinaryBoundAtTwenty

namespace OMA.Erdos1052Z11AtMostTenLargeAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11NearSmallProductOfSevenLarge
  (core45_near_ten_small_prefix_of_seven_large_at_twenty)
open OMA.Erdos1052Z11FarTenSmallOfSevenLarge
  (core45_far_ten_small_prefix_with_nine_large_at_twenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

/-- Nine or more large exteriors leave at least ten small exteriors, with
a sharper product bound when both close primes are absent. -/
theorem core45_nine_or_ten_large_profiles_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → 9 ≤ G.card → T.card = 20 ∧ (G.card = 9 ∨ G.card = 10) ∧
      S.card = 20 - G.card ∧
      (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 271) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 250)) := by
  intro P T S G hCount hG
  obtain ⟨hT, hPart, _, _, _, _⟩ :=
    core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore hCount (show 6 ≤ G.card by omega)
  change T.card = 20 at hT
  change S.card + G.card = T.card at hPart
  have hOfPrefix {power : ℕ}
      (hPrefix : ∃ U ⊆ S, U.card = 10 ∧ (∏ p ∈ U, p) ≤ 10 ^ power) :
      G.card ≤ 10 ∧ (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + power) := by
    obtain ⟨U, hUS, hUCard, hProduct⟩ := hPrefix
    have hSmall : U.card ≤ S.card := Finset.card_le_card hUS
    have hRemainder : (S \ U).card = 10 - G.card := by
      rw [Finset.card_sdiff_of_subset hUS, hUCard]
      omega
    refine ⟨by omega, ?_⟩
    have hRest : (∏ p ∈ S \ U, p) ≤ 10 ^ (45 * (10 - G.card)) := calc
      _ ≤ ∏ _p ∈ S \ U, (10 : ℕ) ^ 45 :=
        Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      _ = _ := by rw [Finset.prod_const, hRemainder, pow_mul]
    rw [← Finset.prod_sdiff hUS, pow_add]
    exact Nat.mul_le_mul hRest hProduct
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
      G.card ≤ 10 ∧ (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 250) :=
    hOfPrefix (core45_far_ten_small_prefix_with_nine_large_at_twenty
      h hS hm4 he4 hb hCore hAbsent hCount hG)
  have hGeneral : G.card ≤ 10 ∧ (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 271) := by
    by_cases hc : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcD⟩ := hc
      exact hOfPrefix (core45_near_ten_small_prefix_of_seven_large_at_twenty
        h hS hm4 he4 hb hCore hc hcD hCount (show 7 ≤ G.card by omega))
    · obtain ⟨hUpper, hProduct⟩ := hFar (fun c hcMem hcD => hc ⟨c, hcMem, hcD⟩)
      exact ⟨hUpper, hProduct.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  exact ⟨hT, by have hUpper := hGeneral.1; omega, by omega, hGeneral.2, fun hAbsent => (hFar hAbsent).2⟩

/-- With at most twenty exteriors, at most ten exceed the cutoff. -/
theorem core45_at_most_ten_large_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card ≤ 10 := by
  intro P T G hCount
  by_cases hG : 9 ≤ G.card
  · obtain ⟨_, hCases, _, _, _⟩ :=
      core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hG
    change G.card = 9 ∨ G.card = 10 at hCases
    omega
  · omega

#print axioms core45_nine_or_ten_large_profiles_at_twenty
#print axioms core45_at_most_ten_large_at_twenty

end OMA.Erdos1052Z11AtMostTenLargeAtTwenty
