import Erdos1052Z11SingleNonseedSeedCountsAt2362
import Erdos1052Z11NearFourPairSmallLinkShapes
import Erdos1052Z11NearBinaryLinkDelta
import Erdos1052Z11NearElevenLink2362
import Erdos1052Z11PrimeBinarySeedOrder
import Erdos1052Z11PrimeElevenSeedOrder
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearThreeSmallSeedsAt2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 closePrimes floor_and_cases_of_balance)
open OMA.Erdos1052Z11SingleNonseedSeedCountsAt2362
  (core45_single_large_nonseed_binary_halves_at_2362 core45_single_large_nonseed_small_seed_counts_at_2362)
open OMA.Erdos1052Z11SingleLargeNonseedAt2362AtTwenty (core45_single_large_nonseed_at_2362_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11NearSixLargeShortSeedPacking (core45_near_six_large_eighth_and_seed_packing_of_indices)
open OMA.Erdos1052Z11NearFourPairSmallLinkShapes (core45_saturated_small_seed_link_shapes_and_weight)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11NearBinaryLinkDelta (near_binary_link_not_dvd_of_weight_ge_30)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11NearElevenLink2362 (near_eleven_link_not_dvd_at_2362)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 5000

/-- Three small seed primes would fill the six places beyond the close
prefix with disjoint links. One supplier has binary weight at least 88,
and the checked successor forms rule out that link. -/
theorem core45_near_single_large_nonseed_two_small_seeds_at_2362 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → K.card ≤ 2 := by
  intro P T G S m e N X Y K hCount hG hOne
  by_contra! hMany
  let s := m / 2
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change e = 2362 at he
  change m % 4 = 2 at hm4
  have hs := core45_single_large_nonseed_binary_halves_at_2362 h hS hm4 he4 hb hCore he hCount hG hOne
  change s = 2657 ∨ s = 2659 at hs
  have hsEq : s = m / 2 := rfl
  have hmEq : 2 * s = m := by omega
  have hsPrime : s.Prime := by rcases hs with hEq | hEq <;> rw [hEq] <;> norm_num
  have hsOdd : Odd s := by rcases hs with hEq | hEq <;> rw [hEq] <;> decide
  have htPrime : (e / 2).Prime := by rw [he]; norm_num
  have htOdd : Odd (e / 2) := by rw [he]; decide
  have hsMem := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore
    (show m ≤ 109630 by omega)).1
  obtain ⟨rLarge, hrEq, hrW, _⟩ := core45_single_large_nonseed_at_2362_at_twenty
    h hS hm4 he4 hb hCore he hCount hG hOne
  change N = {rLarge} at hrEq
  change w rLarge ≤ 4086 at hrW
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hVal
  rw [hG, hOne, hrEq, Finset.sum_singleton] at hVal
  have hW : 844 ≤ ∑ p ∈ S, w p := by omega
  obtain ⟨U, hUS, _, hcU, hUHi, hUCat, hUNo, hUW, hSupply, _, hKHi, hPack⟩ :=
    core45_near_six_large_eighth_and_seed_packing_of_indices h hS hm4 he4 hb hCore hc hcD hCount hG
      hsMem hsPrime (show 191 ≤ e / 2 by omega) (show e / 2 ≤ 62317 by omega) htPrime
  let R := S \ U
  let L := R \ K
  change K.card ≤ 3 at hKHi
  have hKCard : K.card = 3 := by omega
  obtain ⟨hRCard, hCoverage⟩ := hPack (show 3 ≤ K.card by omega)
  change R.card = 6 at hRCard
  have hKR : K ⊆ R := by
    intro p hp
    obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hpSeed.elim (hUNo p hpU).1 (hUNo p hpU).2⟩
  have hLCard : L.card = 3 := by
    change (R \ K).card = 3
    rw [Finset.card_sdiff_of_subset hKR, hRCard, hKCard]
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hKP : K ⊆ P := (Finset.filter_subset _ _).trans hSP
  have h5 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by rw [he]; decide +kernel
  have hKW : (∑ p ∈ K, w p) = 3 := by
    rw [Finset.sum_congr rfl (g := fun _ => 1) ?_]
    · simpa using hKCard
    · intro p hp
      obtain ⟨hpPrime, hpTwo⟩ := hP p (hKP hp)
      rcases (Finset.mem_filter.mp hp).2 with hpX | hpY
      · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0)
          (hpX.trans (Nat.div_dvd_of_dvd h5))
      · have hpRaw : p ∣ 1 + 11 ^ e := hpY.trans (Nat.div_dvd_of_dvd h122)
        rw [Nat.add_comm 1] at hpRaw
        exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0) hpRaw
  have hSumU := Finset.sum_sdiff (f := w) hUS
  have hSumK := Finset.sum_sdiff (f := w) hKR
  change (∑ p ∈ R, w p) + (∑ p ∈ U, w p) = ∑ p ∈ S, w p at hSumU
  change (∑ p ∈ L, w p) + (∑ p ∈ K, w p) = ∑ p ∈ R, w p at hSumK
  change (∑ p ∈ U, w p) ≤ 577 at hUW
  have hLW : 264 ≤ ∑ p ∈ L, w p := by omega
  obtain ⟨r, hr, hrW⟩ : ∃ r ∈ L, 88 ≤ w r := by
    by_contra! hLight
    have hLe : (∑ p ∈ L, w p) ≤ ∑ p ∈ L, (87 : ℕ) :=
      Finset.sum_le_sum fun p hp => Nat.le_of_lt_succ (hLight p hp)
    simp only [Finset.sum_const, smul_eq_mul, hLCard] at hLe
    omega
  obtain ⟨x, hxK, hrDvd⟩ := hCoverage r hr
  obtain ⟨a,k,j,F,H,ha,hrEq,hxEq,hF,hH,hrLo,hrHi,hxHi⟩ :=
    core45_saturated_small_seed_link_shapes_and_weight h hS hm4 he4 hb hCore hc hcD
      hUS hcU hUHi hUCat hKR (show R.card = 2 * K.card by omega) hSupply hCoverage hr hxK hrDvd
  have haLo : 88 ≤ a := ha ▸ hrW
  have hxS := (Finset.mem_filter.mp hxK).1
  have hxP := hSP hxS
  have hxPrime := (hP x hxP).1
  have hxCore := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxS).1).2
  have hxLo := (floor_and_cases_of_balance hP E hm4 he4 hb hCP x hxP hxCore).1
  rcases (Finset.mem_filter.mp hxK).2 with hxX | hxY
  · have hxRaw : x ∣ 2 ^ m + 1 := hxX.trans (Nat.div_dvd_of_dvd h5)
    rw [← hmEq] at hxRaw
    have hxOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed hxPrime (by omega) hsPrime hsOdd hxRaw
    exact near_binary_link_not_dvd_of_weight_ge_30 hb hs (by omega : 30 ≤ a)
      hrEq hF hxEq hH hrLo hrHi hxHi hxOrder hxRaw
  · have hxRaw : x ∣ 1 + 11 ^ e := hxY.trans (Nat.div_dvd_of_dvd h122)
    rw [show e = 2 * (e / 2) by omega] at hxRaw
    have hxOrder := four_mul_index_dvd_prime_sub_one_of_eleven_seed hxPrime (by omega) htPrime htOdd hxRaw
    rw [he] at hxOrder hxRaw
    exact near_eleven_link_not_dvd_at_2362 hb haLo hrEq hF hxEq hH hrLo hrHi hxHi hxOrder hxRaw

/-- Both profiles have at most two small seed primes, including at most
one divisor of the eleven seed. -/
theorem core45_single_large_nonseed_two_small_seeds_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → K.card ≤ 2 ∧ (S.filter (fun p => p ∣ Y)).card ≤ 1 := by
  intro P T G S m e N X Y K hCount hG hOne
  obtain ⟨_, hOneBinary, hFar⟩ := core45_single_large_nonseed_small_seed_counts_at_2362
    h hS hm4 he4 hb hCore he hCount hG hOne
  have hCard : K.card ≤ 2 := by
    by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcD⟩ := hNear
      exact core45_near_single_large_nonseed_two_small_seeds_at_2362
        h hS hm4 he4 hb hCore hc hcD he hCount hG hOne
    · exact hFar fun c hc hcD => hNear ⟨c, hc, hcD⟩
  change (S.filter (fun p => p ∣ Y)).card + 1 ≤ K.card at hOneBinary
  exact ⟨hCard, by omega⟩

#print axioms core45_near_single_large_nonseed_two_small_seeds_at_2362
#print axioms core45_single_large_nonseed_two_small_seeds_at_2362

end OMA.Erdos1052Z11NearThreeSmallSeedsAt2362
