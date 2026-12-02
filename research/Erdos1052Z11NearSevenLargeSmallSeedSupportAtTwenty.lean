import Erdos1052Z11NearNineSmallCatalogOfSevenLarge
import Erdos1052Z11NearEightSeedOrdersAtTwenty
import Erdos1052Z11SevenLargeExponentBoundsAtTwenty

namespace OMA.Erdos1052Z11NearSevenLargeSmallSeedSupportAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeList)
open OMA.Erdos1052Z11NearNineSmallCatalogOfSevenLarge (core45_near_nine_small_catalog_at_twenty_of_seven_large)
open OMA.Erdos1052Z11NearEightSeedOrdersAtTwenty
  (near_eight_prefix_prime_not_dvd_binary_at_twenty near_eight_prefix_prime_not_dvd_eleven_at_twenty)
open OMA.Erdos1052Z11SevenLargeExponentBoundsAtTwenty (core45_seven_large_at_twenty_exponent_bounds)
open OMA.Erdos1052Z11NearTwentyBinaryHalfCatalog (nearTwentyBinaryHalfIndices core45_binary_half_mem_below_130535)
open OMA.Erdos1052Z11SevenLargeElevenIndexCatalogAtTwenty
  (sevenLargeElevenPrimeIndicesAtTwenty core45_eleven_index_cases_through_139358)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

/-- In a close profile with seven large exteriors, the first nine small
exteriors miss both seeds, leaving at most four small seed factors. -/
theorem core45_near_seven_large_small_seed_support_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 7 → K.card ≤ 4 ∧ (∏ p ∈ K, p) ≤ 10 ^ 180 ∧
      ∃ U ⊆ S, U.card = 9 ∧ c ∈ U ∧ (∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearEightPrimeList) ∧
        (∀ p ∈ U, ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e) ∧
        ∀ p ∈ U, ∀ q ∈ T \ U, p < q := by
  intro P T S G m e K hCount hG
  let s := m / 2
  let t := e / 2
  obtain ⟨hmHi, heHi, hsPrime, _, _⟩ :=
    core45_seven_large_at_twenty_exponent_bounds h hS hm4 he4 hb hCore hCount hG
  have hsMem : s ∈ nearTwentyBinaryHalfIndices :=
    (core45_binary_half_mem_below_130535 h hS hm4 he4 hb hCore hmHi).1
  have htCases : (t.Prime ∧ t ∈ sevenLargeElevenPrimeIndicesAtTwenty) ∨
      t = 191 ^ 2 ∨ t = 191 * 193 ∨ t = 193 ^ 2 :=
    core45_eleven_index_cases_through_139358 h hS hm4 he4 hb hCore heHi
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmEq : m = 2 * s := by dsimp only [s]; omega
  have heEq : e = 2 * t := by dsimp only [t]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have htLo : 191 ≤ t := by
    have heCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at heCases
    dsimp only [t]
    omega
  obtain ⟨U, hUS, hUCard, hcU, hCat, hOrder⟩ :=
    core45_near_nine_small_catalog_at_twenty_of_seven_large h hS hm4 he4 hb hCore hc hcD hCount hG
  change U ⊆ S at hUS
  have hAvoid (p : ℕ) (hp : p ∈ U) : ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e := by
    have hpP : p ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hUS hp)).1).1
    have hpPrime := Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
    rw [hmEq, heEq]
    exact ⟨near_eight_prefix_prime_not_dvd_binary_at_twenty hpPrime (hCat p hp) hsMem hsPrime hsOdd,
      near_eight_prefix_prime_not_dvd_eleven_at_twenty hpPrime (hCat p hp) htLo htCases⟩
  have hKSub : K ⊆ S \ U := by
    intro p hp
    obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hpSeed.elim (hAvoid p hpU).1 (hAvoid p hpU).2⟩
  have hSCard : S.card ≤ 13 := by
    have hPartition : S.card + G.card = T.card := by
      simpa only [S, G, not_le] using
        Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
    omega
  have hDiff : (S \ U).card ≤ 4 := by
    rw [Finset.card_sdiff_of_subset hUS, hUCard]
    omega
  have hKCard := (Finset.card_le_card hKSub).trans hDiff
  have hKProd : (∏ p ∈ K, p) ≤ 10 ^ 180 := calc
    _ ≤ ∏ _p ∈ K, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hKSub hp)).1).2
    _ = (10 ^ 45) ^ K.card := Finset.prod_const _
    _ ≤ (10 ^ 45) ^ 4 := Nat.pow_le_pow_right (by decide) hKCard
    _ = 10 ^ 180 := (pow_mul 10 45 4).symm
  exact ⟨hKCard, hKProd, U, hUS, hUCard, hcU, hCat, hAvoid, hOrder⟩

#print axioms core45_near_seven_large_small_seed_support_at_twenty

end OMA.Erdos1052Z11NearSevenLargeSmallSeedSupportAtTwenty
