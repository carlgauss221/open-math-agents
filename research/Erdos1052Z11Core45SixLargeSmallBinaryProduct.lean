import Erdos1052Z11Core45SixLargeAtTwentyBounds
import Erdos1052Z11FarSmallElevenProductAtTwenty
import Erdos1052Z11NearSmallElevenProductAtTwenty
import Erdos1052Z11SixLargeSmallBinaryCertificate
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SixLargeSmallBinaryProduct

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_binary_bound)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11FarSmallElevenProductAtTwenty
  (core45_far_nine_small_exteriors_catalog small_seed_product_le_of_avoiding_prefix)
open OMA.Erdos1052Z11NearSmallElevenProductAtTwenty (core45_near_six_small_exteriors_catalog)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList beforeSixthTable)
open OMA.Erdos1052Z11SixLargeSmallBinaryCertificate
  (far_six_large_small_binary_not_dvd near_six_large_small_binary_not_dvd)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option exponentiation.threshold 1000

/-- The short exterior prefixes contribute no factors to the binary seed.
The other small exteriors give the displayed bounds on its small part. -/
theorem core45_six_large_at_twenty_small_binary_product {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let U := S.filter (fun p => p ∣ X)
    T.card ≤ 20 → G.card = 6 → (∏ p ∈ U, p) ≤ 10 ^ 360 ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → (∏ p ∈ U, p) ≤ 10 ^ 225) := by
  intro P T S G X U hCount hG
  let m := padicValNat 2 n
  change m % 4 = 2 at hm4
  have hm := core45_six_large_at_twenty_binary_bound h hS hm4 he4 hb hCore hCount hG
  change m ≤ 77758 at hm
  have hsCat := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore (hm.trans (by decide))).1
  have hsPrime : (m / 2).Prime := by
    rcases (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).2 with hp | hLarge
    · exact hp
    · change 12530018 ≤ m at hLarge
      omega
  have hmEq : 2 * (m / 2) = m := by omega
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    (hP p (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1).1
  have hSCard : S.card ≤ 14 := by
    have hPart : S.card + G.card = T.card := by
      simpa only [S, G, not_le] using
        Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
    omega
  have hAvoidX (p : ℕ) (hRaw : ¬ p ∣ (2 : ℕ) ^ (2 * (m / 2)) + 1) : ¬ p ∣ X := by
    intro hDvd
    apply hRaw
    rw [hmEq]
    exact hDvd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hSize (p : ℕ) (hp : p ∈ S) := (Finset.mem_filter.mp hp).2
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : (∏ p ∈ U, p) ≤ 10 ^ 225 := by
    obtain ⟨A, hAS, hACard, hCat⟩ := core45_far_nine_small_exteriors_catalog h hS hm4 he4 hb hCore hAbsent
    change A ⊆ S at hAS
    exact small_seed_product_le_of_avoiding_prefix (k := 5) hAS (by omega) hSize fun p hp =>
      hAvoidX p (far_six_large_small_binary_not_dvd (hPrime p (hAS hp)) hsPrime hsCat (hCat p hp))
  refine ⟨?_, hFar⟩
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    obtain ⟨A, hAS, hACard, hCat⟩ := core45_near_six_small_exteriors_catalog h hS hm4 he4 hb hCore hc hcD
    change A ⊆ S at hAS
    apply small_seed_product_le_of_avoiding_prefix (k := 8) hAS (by omega) hSize
    intro p hp
    have hpList : p = c ∨ p ∈ beforeSixthList b c := by
      simpa only [beforeSixthTable, List.mem_toFinset] using hCat p hp
    exact hAvoidX p (near_six_large_small_binary_not_dvd (hPrime p (hAS hp)) hsPrime hsCat hb hc hpList)
  · exact (hFar (fun c hc hcD => hClose ⟨c, hc, hcD⟩)).trans (by decide +kernel)

#print axioms core45_six_large_at_twenty_small_binary_product

end OMA.Erdos1052Z11Core45SixLargeSmallBinaryProduct
