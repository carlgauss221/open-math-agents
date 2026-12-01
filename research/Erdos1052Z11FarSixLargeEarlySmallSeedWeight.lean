import Erdos1052Z11FarSixLargeTwentyElevenThrough1294
import Erdos1052Z11FarPrefixSeedsThrough1294
import Erdos1052Z11CompositeSeedBlocksThrough1294
import Erdos1052Z11SixLargeEarlySmallBinarySupport
import Erdos1052Z11Core45ElevenSmallFactorThrough914
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSixLargeEarlySmallSeedWeight

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11FarSixLargeTwentyElevenThrough1294 (core45_far_six_large_twenty_eleven_cases_below1574)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1294
  (eleven_seed_composite_through_1294 binary_sophie_composite_blocks_through_1294)
open OMA.Erdos1052Z11Core45ElevenSmallFactorThrough914
  (core45_eleven_small_factor_of_single_large_of_not_prime)
open OMA.Erdos1052Z11Core45SixLargeSmallBinaryProduct (core45_six_large_at_twenty_small_binary_product)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarPrefixSeedsThrough1294
  (far_prefix_prime_not_dvd_binary_through_1294 far_prefix_prime_not_dvd_eleven_through_1294)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight (core45_far_small_subset_binary_weight_le)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarSmallElevenProductAtTwenty (core45_far_nine_small_exteriors_catalog)
open OMA.Erdos1052Z11SixLargePrefixWeightCaps (far_six_large_prefix_binary_weight_le)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open private small_support_card_of_two_large_blocks from Erdos1052Z11SixLargeEarlySmallBinarySupport
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 2000

/-- At the early middle exponents in a distant profile, the small support
includes two binary seed divisors and one eleven seed divisor. The nine
prefix primes avoid all three, leaving at most two more places. -/
theorem core45_far_six_large_early_seed_counts_and_small_weight {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let Kx := S.filter (fun p => p ∣ X)
    let Ky := S.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 6 → e < 1574 → m / 2 ∈ binaryHalvesThrough1294 →
      2 ≤ Kx.card ∧ 1 ≤ Ky.card ∧ (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 903 := by
  intro P T S G m e X Y Kx Ky hCount hG heHi hs
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨he, hB, hE, _⟩ := core45_far_six_large_twenty_eleven_cases_below1574
    h hS hm4 he4 hb hCore hAbsent hCount hG heHi
  have heOld : e = 1138 ∨ e = 1214 ∨ e = 1294 := Or.inr he
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (hTP hp)).1
  obtain ⟨hSeeds, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hSeeds
  change Nat.Coprime X Y at hCoprime
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmEq : 2 * (m / 2) = m := by omega
  obtain ⟨A, B, hProd, hALarge, hBLarge, hAComp, hBComp⟩ :=
    binary_sophie_composite_blocks_through_1294 hs
  rw [hmEq] at hProd
  change A * B = X at hProd
  change (G.filter (fun p => p ∣ X)).card = 2 at hB
  have hX := (dvd_mul_right X Y).trans hSeeds
  have hXSmall : (∏ p ∈ Kx, p) ≤ 10 ^ 360 :=
    (core45_six_large_at_twenty_small_binary_product h hS hm4 he4 hb hCore hCount hG).1
  have hXSmall' := hXSmall.trans_lt (show (10 : ℕ) ^ 360 < 10 ^ 361 from by decide +kernel)
  have hSm := small_support_card_of_two_large_blocks (L := 10 ^ 45) hPrime
    (hProd.symm ▸ hX) (hProd.symm ▸ hB) (hProd.symm ▸ hXSmall'.trans hALarge)
    (hProd.symm ▸ hXSmall'.trans hBLarge) hAComp
  rw [hProd] at hSm
  have hKx : 2 ≤ Kx.card := hSm.2 hBComp
  have hKy : 1 ≤ Ky.card := Finset.card_pos.mpr
    (core45_eleven_small_factor_of_single_large_of_not_prime h hS hm4 he4 hb hCore
      hE (eleven_seed_composite_through_1294 heOld).2)
  let K := Kx ∪ Ky
  have hKDis : Disjoint Kx Ky := Finset.disjoint_left.mpr (by
    intro p hpX hpY
    obtain ⟨hpS, hpX⟩ := Finset.mem_filter.mp hpX
    obtain ⟨_, hpY⟩ := Finset.mem_filter.mp hpY
    have hpOne := Nat.dvd_gcd hpX hpY
    rw [hCoprime.gcd_eq_one] at hpOne
    exact (hPrime p (hST hpS)).ne_one (Nat.dvd_one.mp hpOne))
  have hK : 3 ≤ K.card := by rw [show K = Kx ∪ Ky from rfl, Finset.card_union_of_disjoint hKDis]; omega
  have hKS : K ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hKW : (∑ p ∈ K, w p) = K.card := calc
    _ = ∑ _p ∈ K, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpPrime, hpTwo⟩ := hP p (hTP (hST (hKS hp)))
      rcases Finset.mem_union.mp hp with hx | hy
      · have hpDvd := (Finset.mem_filter.mp hx).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
        exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpDvd
      · have hpDvd := (Finset.mem_filter.mp hy).2.trans (Nat.div_dvd_of_dvd h122)
        rw [Nat.add_comm 1] at hpDvd
        exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0) hpDvd
    _ = _ := by simp
  obtain ⟨U, hUS, hUC, hCat⟩ := core45_far_nine_small_exteriors_catalog h hS hm4 he4 hb hCore hAbsent
  change U ⊆ S at hUS
  have hUW := far_six_large_prefix_binary_weight_le hUC.le hCat
  have hUK : Disjoint U K := Finset.disjoint_left.mpr (by
    intro p hpU hpK
    rcases Finset.mem_union.mp hpK with hpX | hpY
    · have hNo := far_prefix_prime_not_dvd_binary_through_1294 (hCat p hpU) hs
        (hPrime p (hST (hUS hpU)))
      rw [hmEq] at hNo
      exact hNo (Finset.mem_filter.mp hpX).2
    · exact far_prefix_prime_not_dvd_eleven_through_1294 (hCat p hpU) heOld (Finset.mem_filter.mp hpY).2)
  let R := S \ (U ∪ K)
  have hUnion : U ∪ K ⊆ S := Finset.union_subset hUS hKS
  have hParts : R.card + (U ∪ K).card = S.card := Finset.card_sdiff_add_card_eq_card hUnion
  rw [Finset.card_union_of_disjoint hUK, hUC] at hParts
  have hSCard : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hRW := core45_far_small_subset_binary_weight_le h hS hm4 he4 hb hCore hAbsent
    (show R ⊆ S from Finset.sdiff_subset)
  have hEq := Finset.sum_sdiff (f := w) hUnion
  rw [Finset.sum_union hUK, hKW] at hEq
  change (∑ p ∈ R, w p) + ((∑ p ∈ U, w p) + K.card) = (∑ p ∈ S, w p) at hEq
  change (∑ p ∈ U, w p) ≤ 620 at hUW
  change (∑ p ∈ R, w p) ≤ 126 * R.card + 28 at hRW
  refine ⟨hKx, hKy, ?_⟩
  change (∑ p ∈ S, w p) ≤ 903
  omega

#print axioms core45_far_six_large_early_seed_counts_and_small_weight

end OMA.Erdos1052Z11FarSixLargeEarlySmallSeedWeight
