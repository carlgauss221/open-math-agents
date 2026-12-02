import Erdos1052Z11NearExcludeTenLargeAtTwenty
import Erdos1052Z11FarExplicitBoundsAtTwenty
import Erdos1052Z11NearFourLargeAtTwentySmallProduct
import Erdos1052Z11NearFourteenElevenSmall
import Erdos1052Z11NearTenPrefixBudget
import Erdos1052Z11EightLargeElevenPowerBound

namespace OMA.Erdos1052Z11Core45BetterBoundsAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExcludeTenLargeAtTwenty
  (core45_at_most_nine_large_at_twenty core45_near_twenty_effective_tail_cap)
open OMA.Erdos1052Z11FarExplicitBoundsAtTwenty (core45_far_bounds_at_twenty)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_near_six_large_at_twenty_exponents)
open OMA.Erdos1052Z11Core45MixedDenominatorProductBound (core45_n_le_of_large_count_and_small_product)
open OMA.Erdos1052Z11Core45ExteriorParity (core45_even_exterior_card)
open OMA.Erdos1052Z11NearFourLargeAtTwentySmallProduct (core45_near_small_product_of_card)
open OMA.Erdos1052Z11NearFourteenTenSmallExteriors (near_prefix_in_original_exterior)
open OMA.Erdos1052Z11NearFourteenNinthCut (near_fourteen_ninth_cut_with_catalogs_of_tail_cap)
open OMA.Erdos1052Z11NearTenPrefixBudget (near_ten_prefix_budget)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11SevenLargeBinaryCapsAtTwenty (core45_seven_large_binary_caps_at_twenty)
open OMA.Erdos1052Z11EightLargeBinaryCapsAllEleven (core45_eight_large_binary_le_at_twenty)
open OMA.Erdos1052Z11EightLargeElevenPowerBound (core45_eleven_power_bound_of_large_count)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open private seed_powers_lt_of_denominator_count from Erdos1052Z11Core45CoarseSmallLargeCountExponents

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1200000

/-- With nine large exteriors, the certified ten-prime prefix and the
remaining small prime give a product bound for all small exteriors. -/
theorem core45_near_small_product_of_nine_large_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → (∏ p ∈ S, p) ≤ 10 ^ 310 := by
  intro P T S G hCount hNine
  have hLarge : 9 ≤ G.card := hNine.ge
  obtain ⟨hDP, hTail⟩ := core45_near_twenty_effective_tail_cap h hS hb hCore hc hcD hCount hLarge
  obtain ⟨p,q,r,s,t,u,v,w,z,hOuter,hOrder,_,_,_,
    hpHi,hqHi,hrHi,hsHi,htHi,huHi,hvHi,hwHi,hzHi,_⟩ :=
    near_fourteen_ninth_cut_with_catalogs_of_tail_cap h hS hm4 he4 hb hCore hc hcD hCount hDP hTail
  let U := ([c,p,q,r,s,t,u,v,w,z] : List ℕ).toFinset
  have hNodup := hOrder.imp ne_of_lt
  obtain ⟨hDistinct, hU⟩ := near_prefix_in_original_exterior hb hc
    (hDP (Finset.mem_insert_self c _)) hNodup hOuter
  obtain ⟨hCard, hShort, _, hProd⟩ :=
    near_ten_prefix_budget hDistinct hc hpHi hqHi hrHi hsHi htHi huHi hvHi hwHi hzHi
  change U ⊆ T at hU
  change U.card = 10 at hCard
  have hUS : U ⊆ S := fun p hp =>
    Finset.mem_filter.mpr ⟨hU hp, (hShort p hp).le.trans (by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 45)⟩
  have hPart : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hRemain : (S \ U).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hUS]
    omega
  have hOther : (∏ p ∈ S \ U, p) ≤ (10 : ℕ) ^ 45 := calc
    _ ≤ ∏ _p ∈ S \ U, (10 : ℕ) ^ 45 :=
      Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    _ = ((10 : ℕ) ^ 45) ^ (S \ U).card := Finset.prod_const _
    _ ≤ _ := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ) ^ 45) hRemain
  rw [← Finset.prod_sdiff hUS]
  exact (Nat.mul_le_mul hOther hProd).trans_eq (pow_add (10 : ℕ) 45 265).symm

/-- With at most twenty exteriors, both 45-prime cores have these explicit
bounds on the seed exponents and on the integer. -/
theorem core45_bounds_at_twenty_refined {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 20 → padicValNat 2 n ≤ 213670 ∧ n.factorization 11 ≤ 491634 ∧
      n ≤ (10 : ℕ) ^ 1041041 := by
  intro P T hCount
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  swap
  · obtain ⟨hm, he, hn⟩ := core45_far_bounds_at_twenty h hS hm4 he4 hb hCore
      (fun c hc hcD => hClose ⟨c, hc, hcD⟩) hCount
    exact ⟨hm.trans (by decide), he.trans (by decide),
      hn.trans (Nat.pow_le_pow_right (by decide) (by decide))⟩
  obtain ⟨c, hc, hcD⟩ := hClose
  have hGHi : G.card ≤ 9 := core45_at_most_nine_large_at_twenty h hS hm4 he4 hb hCore hCount
  by_cases hNine : G.card = 9
  · have hmBound : m ≤ if G.card = 9 then 213670 else 394346 :=
      (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).1
    have hProd : (∏ p ∈ S, p) ≤ 10 ^ 310 :=
      core45_near_small_product_of_nine_large_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hNine
    have hDepth : G.card + 2 ≤ 11 := by omega
    refine ⟨by simpa only [hNine, if_true] using hmBound, ?_, ?_⟩
    · let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
      obtain ⟨_, _, hTotal, hBLo, hELo, hNLo⟩ :=
        core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore hCount (show 6 ≤ G.card by omega)
      change _ + E.card + _ = G.card at hTotal
      change 1 ≤ E.card at hELo
      have hEHi : E.card ≤ 6 := by omega
      have hRank : 2 ^ 10 - 2 ^ (10 - E.card) ≤ 1008 := by
        have hFloor : (2 : ℕ) ^ 4 ≤ 2 ^ (10 - E.card) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      change e % 4 = 2 at he4
      have hRound : e < 491638 → e ≤ 491634 := by omega
      let L : ℕ := 4095 * 10 ^ 504
      have hLPos : 0 < L := by decide +kernel
      have hPow : (11 : ℕ) ^ e ≤ 122 * 10 ^ 310 * L ^ (2 ^ 10 - 2 ^ (10 - E.card)) :=
        core45_eleven_power_bound_of_large_count (r := 10) (M := 10 ^ 310) (L := L)
          h hS hm4 he4 hb hCore (show G.card + 1 = 10 by omega) hELo hProd (by decide +kernel)
      have hNumeric : 122 * 10 ^ 310 * L ^ 1008 < (11 : ℕ) ^ 491638 := by decide +kernel
      have hePow : (11 : ℕ) ^ e < 11 ^ 491638 :=
        (hPow.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLPos hRank))).trans_lt hNumeric
      exact hRound ((Nat.pow_lt_pow_iff_right (by decide)).mp hePow)
    · exact core45_n_le_of_large_count_and_small_product (p := 310) (d := 11)
        h hS hm4 he4 hb hCore hDepth (by decide) hProd
  have hSHi : S.card ≤ 20 := (Finset.card_le_card (Finset.filter_subset _ _)).trans hCount
  have hProd : (∏ p ∈ S, p) ≤ 10 ^ 773 :=
    core45_near_small_product_of_card h hS hm4 he4 hb hCore hc hcD 20 hSHi
  have hDepth : G.card + 2 ≤ 10 := by omega
  have hBinary : m ≤ 213670 := by
    by_cases hEight : G.card = 8
    · exact (core45_eight_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hEight).1.trans
        (by decide)
    by_cases hSeven : G.card = 7
    · exact (core45_seven_large_binary_caps_at_twenty h hS hm4 he4 hb hCore hCount hSeven).1.trans
        (by decide)
    by_cases hSix : G.card = 6
    · exact (core45_near_six_large_at_twenty_exponents h hS hm4 he4 hb hCore hc hcD hCount hSix).1.trans
        (by decide)
    have hD : G.card + 2 ≤ 7 := by omega
    have hPower := (seed_powers_lt_of_denominator_count (d := 7) (M := 10 ^ 773) (L := 10 ^ 971)
      h hS hm4 he4 hb hCore hD hProd (by decide +kernel)).1
    have hCut : ((10 : ℕ) ^ 971) ^ 64 < 2 ^ 213671 := by decide +kernel
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide)).mp (hPower.trans hCut))
  have hePow := (seed_powers_lt_of_denominator_count (d := 10) (M := 10 ^ 773) (L := 10 ^ 971)
    h hS hm4 he4 hb hCore hDepth hProd (by decide +kernel)).2
  have hNumeric : ((10 : ℕ) ^ 971) ^ 512 < 11 ^ 491635 := by decide +kernel
  have hEleven : e ≤ 491634 :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide)).mp (hePow.trans hNumeric))
  have hInteger : n ≤ 10 ^ 994961 :=
    core45_n_le_of_large_count_and_small_product (p := 773) (d := 10)
      h hS hm4 he4 hb hCore hDepth (by decide) hProd
  exact ⟨hBinary, hEleven, hInteger.trans (Nat.pow_le_pow_right (by decide) (by decide))⟩

/-- The binary half-index is prime in this explicit interval. -/
theorem core45_binary_half_index_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let s := padicValNat 2 n / 2
    T.card ≤ 20 → s.Prime ∧ 2503 ≤ s ∧ s ≤ 106835 := by
  intro P T s hCount
  have hHi := (core45_bounds_at_twenty_refined h hS hm4 he4 hb hCore hCount).1
  obtain ⟨hLo, hCases⟩ := core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore
  exact ⟨hCases.resolve_right (by omega), by dsimp [s]; omega, by dsimp [s]; omega⟩

/-- Exceeding any refined bound forces at least twenty-two exteriors. -/
theorem core45_at_least_twenty_two_exteriors_of_refined_bound {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    213670 < padicValNat 2 n ∨ 491634 < n.factorization 11 ∨ (10 : ℕ) ^ 1041041 < n →
      22 ≤ T.card := by
  intro P T hAbove
  have hEven : T.card % 2 = 0 := core45_even_exterior_card h hS hm4 he4 hb hCore
  by_contra hSmall
  have hCount : T.card ≤ 20 := by omega
  obtain ⟨hm, he, hn⟩ := core45_bounds_at_twenty_refined h hS hm4 he4 hb hCore hCount
  rcases hAbove with hm' | he' | hn'
  · exact hm'.not_ge hm
  · exact he'.not_ge he
  · exact hn'.not_ge hn

#print axioms core45_near_small_product_of_nine_large_at_twenty
#print axioms core45_bounds_at_twenty_refined
#print axioms core45_binary_half_index_at_twenty
#print axioms core45_at_least_twenty_two_exteriors_of_refined_bound

end OMA.Erdos1052Z11Core45BetterBoundsAtTwenty
