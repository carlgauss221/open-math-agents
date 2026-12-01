import Erdos1052Z11NearSixLargeShortSeedPacking
import Erdos1052Z11NearBinaryIndexAt1138
import Erdos1052Z11NearPrefixSeedsThrough1294
import Erdos1052Z11SixLargeEarlySmallBinarySupport
import Erdos1052Z11SmallSeedPrimePacking
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearMiddleElevenPacking

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1294
  (binary_sophie_composite_blocks_through_1294 eleven_seed_composite_through_1294)
open OMA.Erdos1052Z11NearPrefixSeedsThrough1294
  (near_prefix_prime_not_dvd_binary_through_1294 near_prefix_prime_not_dvd_eleven_through_1294)
open OMA.Erdos1052Z11Core45SixLargeSmallBinaryProduct (core45_six_large_at_twenty_small_binary_product)
open OMA.Erdos1052Z11Core45ElevenSmallFactorThrough914
  (core45_eleven_small_factor_of_single_large_of_not_prime)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11NearSixLargeShortSeedPacking (core45_near_six_large_eighth_and_seed_packing_of_indices)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private near_eight_small_exterior_catalog from Erdos1052Z11NearBinaryIndexAt1138
open private binary_index_prime_odd from Erdos1052Z11NearPrefixSeedsThrough1294
open private small_support_card_of_two_large_blocks from Erdos1052Z11SixLargeEarlySmallBinarySupport
open private disjoint_support_of_coprime from Erdos1052Z11SmallSeedPrimePacking
open private eleven_quotient_dvd_raw from Erdos1052Z11NearSixLargeShortSeedPrefixBudget
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen
open private small_card_le_fourteen from Erdos1052Z11SixLargeAtTwentyExponents

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2048

/-- The two composite binary blocks and the composite eleven seed each
require a different small prime when their large supports are singletons. -/
theorem core45_three_small_seed_divisors_through_1294 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → E.card = 1 →
    m / 2 ∈ binaryHalvesThrough1294 → (e = 1138 ∨ e = 1214 ∨ e = 1294) →
      3 ≤ K.card := by
  intro P T S G m e X Y B E K hCount hG hB hE hs he
  let V := S.filter (fun p => p ∣ X)
  let J := S.filter (fun p => p ∣ Y)
  change m % 4 = 2 at hm4
  have hmEq : 2 * (m / 2) = m := by omega
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans hTP
  obtain ⟨a, d, hProduct, ha, hd, haComp, hdComp⟩ := binary_sophie_composite_blocks_through_1294 hs
  change a * d = (2 ^ (2 * (m / 2)) + 1) / 5 at hProduct
  rw [hmEq] at hProduct
  have hAD : a * d = X := hProduct
  have hSeeds := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  have hXDvd : X ∣ ∏ p ∈ T, p := (dvd_mul_right X Y).trans hSeeds.1
  have hVProd : (∏ p ∈ V, p) ≤ 10 ^ 360 :=
    (core45_six_large_at_twenty_small_binary_product h hS hm4 he4 hb hCore hCount hG).1
  have hVSmall : (∏ p ∈ V, p) < 10 ^ 361 := hVProd.trans_lt (by decide +kernel)
  have hCounts := small_support_card_of_two_large_blocks (L := 10 ^ 45)
    (fun p hp => (hP p (hTP hp)).1) (hAD.symm ▸ hXDvd) (hAD.symm ▸ hB)
    (hAD.symm ▸ hVSmall.trans ha) (hAD.symm ▸ hVSmall.trans hd) haComp
  rw [hAD] at hCounts
  have hVCard : 2 ≤ V.card := hCounts.2 hdComp
  have hYComp : ¬ Y.Prime := (eleven_seed_composite_through_1294 he).2
  have hJCard : 1 ≤ J.card := Finset.card_pos.mpr
    (core45_eleven_small_factor_of_single_large_of_not_prime h hS hm4 he4 hb hCore hE hYComp)
  have hDisjoint : Disjoint V J :=
    disjoint_support_of_coprime (fun p hp => (hP p (hSP hp)).1) hSeeds.2
  have hUnion : K = V ∪ J := by
    ext p
    simp only [K, V, J, Finset.mem_filter, Finset.mem_union]
    tauto
  rw [hUnion, Finset.card_union_of_disjoint hDisjoint]
  omega

/-- The eight catalogued exteriors and three small seed factors give
the binary successor weight bound for either middle eleven exponent. -/
theorem core45_near_middle_small_weight_le_1019 {n b c : ℕ}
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
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → E.card = 1 →
    m / 2 ∈ binaryHalvesThrough1294 → (e = 1214 ∨ e = 1294) →
      (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1019 := by
  intro P T S G m e B E hCount hG hB hE hs he
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmEq : 2 * (m / 2) = m := by omega
  have hKLo : 3 ≤ K.card :=
    core45_three_small_seed_divisors_through_1294 h hS hm4 he4 hb hCore hCount hG hB hE hs (Or.inr he)
  obtain ⟨A, hAS, hACard, hCatalog, hAWeight⟩ :=
    near_eight_small_exterior_catalog h hS hm4 he4 hb hCore hc hcD hCount hG
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hKS : K ⊆ S := Finset.filter_subset _ _
  have hDisjoint : Disjoint A K := Finset.disjoint_left.mpr fun p hpA hpK => by
    rcases (Finset.mem_filter.mp hpK).2 with hpX | hpY
    · have hpNo := near_prefix_prime_not_dvd_binary_through_1294 (hCatalog p hpA) hs (hP p (hSP (hAS hpA))).1
      rw [hmEq] at hpNo
      exact hpNo hpX
    · exact near_prefix_prime_not_dvd_eleven_through_1294 (hCatalog p hpA) (Or.inr he) hpY
  have hSeedWeight (p : ℕ) (hp : p ∈ K) : w p = 1 := by
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hSP (hKS hp))
    rcases (Finset.mem_filter.mp hp).2 with hpX | hpY
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0)
        (hpX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
    · exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
        (by simpa only [Nat.add_comm 1] using hpY.trans (eleven_quotient_dvd_raw he4))
  have hSCard : S.card ≤ 14 := small_card_le_fourteen hCount hG
  have hSub : A ∪ K ⊆ S := Finset.union_subset hAS hKS
  have hCard := Finset.card_sdiff_add_card_eq_card hSub
  rw [Finset.card_union_of_disjoint hDisjoint, hACard] at hCard
  have hSmallWeight (p : ℕ) (hp : p ∈ S) : w p ≤ 149 :=
    binary_weight_le_of_bound (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2) (by decide +kernel)
  have hRest : (∑ p ∈ S \ (A ∪ K), w p) ≤ (S \ (A ∪ K)).card * 149 := calc
    _ ≤ ∑ _p ∈ S \ (A ∪ K), (149 : ℕ) :=
      Finset.sum_le_sum fun p hp => hSmallWeight p (Finset.mem_sdiff.mp hp).1
    _ = _ := by simp
  have hKWeight : (∑ p ∈ K, w p) = K.card := calc
    _ = ∑ _p ∈ K, (1 : ℕ) := Finset.sum_congr rfl hSeedWeight
    _ = _ := by simp
  have hSum := Finset.sum_sdiff (f := w) hSub
  rw [Finset.sum_union hDisjoint, hKWeight] at hSum
  change (∑ p ∈ S \ (A ∪ K), w p) + ((∑ p ∈ A, w p) + K.card) = (∑ p ∈ S, w p) at hSum
  change (∑ p ∈ A, w p) ≤ 569 at hAWeight
  change (∑ p ∈ S, w p) ≤ 1019
  omega

/-- The generic row certificate saturates the six positions after the
eight-prime prefix at either middle eleven exponent. -/
theorem core45_near_middle_eight_seed_packing_at_1214_or_1294 {n b c : ℕ}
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
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → E.card = 1 →
    m / 2 ∈ binaryHalvesThrough1294 → (e = 1214 ∨ e = 1294) →
      ∃ U ⊆ S, U.card = 8 ∧ c ∈ U ∧ (∀ p ∈ U, p < 1191 * 10 ^ 27) ∧
        (∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) ∧
        (∀ p ∈ U, (¬ p ∣ X) ∧ (¬ p ∣ Y)) ∧ (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 577 ∧
        K ⊆ S \ U ∧ (S \ U).card = 6 ∧ K.card = 3 ∧
        (∀ x ∈ K, ∃ d ∈ (S \ U) \ K, d ∣ x + 1) ∧
        (∀ d ∈ (S \ U) \ K, ∃ x ∈ K, d ∣ x + 1) := by
  intro P T S G m e X Y B E K hCount hG hB hE hs he
  have hKLo : 3 ≤ K.card :=
    core45_three_small_seed_divisors_through_1294 h hS hm4 he4 hb hCore hCount hG hB hE hs (Or.inr he)
  have hsHi : m / 2 ≤ 4021 := of_decide_eq_true (List.all_eq_true.mp
    (by decide : binaryHalvesThrough1294.all (fun k => decide (k ≤ 4021)) = true) _ hs)
  have hmHi : m ≤ 109630 := by omega
  have hsMem := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore hmHi).1
  have hsPrime : (m / 2).Prime := (binary_index_prime_odd _ hs).1
  have ht : e / 2 = 607 ∨ e / 2 = 647 := by omega
  have htPrime : (e / 2).Prime := by rcases ht with hEq | hEq <;> rw [hEq] <;> norm_num
  obtain ⟨U, hUS, hUCard, hcU, hUHi, hUCat, hUNo, hUWeight, hSupply, _, hKUpper, hSat⟩ :=
    core45_near_six_large_eighth_and_seed_packing_of_indices
      h hS hm4 he4 hb hCore hc hcD hCount hG hsMem hsPrime
      (show 191 ≤ e / 2 by omega) (show e / 2 ≤ 62317 by omega) htPrime
  have hKCard : K.card = 3 := le_antisymm hKUpper hKLo
  obtain ⟨hRCard, hCoverage⟩ := hSat hKLo
  have hKR : K ⊆ S \ U := by
    intro p hp
    obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hpSeed.elim (hUNo p hpU).1 (hUNo p hpU).2⟩
  refine ⟨U, hUS, hUCard, hcU, hUHi, hUCat, hUNo, hUWeight, hKR, hRCard, hKCard, ?_, hCoverage⟩
  intro x hx
  obtain ⟨d, hdR, hdDiv⟩ := hSupply x hx
  refine ⟨d, Finset.mem_sdiff.mpr ⟨hdR, ?_⟩, hdDiv⟩
  intro hdK
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hdP := hSP (Finset.mem_sdiff.mp hdR).1
  have hxP := hSP (Finset.mem_sdiff.mp (hKR hx)).1
  obtain ⟨hdPrime, hd2⟩ := hP d hdP
  have hd11 := (Finset.mem_filter.mp hdP).2
  obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  rcases (Finset.mem_filter.mp hdK).2 with hdX | hdY
  · exact hNoBinary d hdPrime hd2 hd11 (hdX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))) x hxP hdDiv
  · exact hNoEleven d hdPrime hd2 hd11 (hdY.trans (eleven_quotient_dvd_raw he4)) x hxP hdDiv

#print axioms core45_three_small_seed_divisors_through_1294
#print axioms core45_near_middle_small_weight_le_1019
#print axioms core45_near_middle_eight_seed_packing_at_1214_or_1294

end OMA.Erdos1052Z11NearMiddleElevenPacking
