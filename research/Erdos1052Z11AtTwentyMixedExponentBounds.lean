import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11Core45BinaryAtTwenty
import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11TwoLargeNonbinaryFromBudget
import Erdos1052Z11TwoAnchorPrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11AtTwentyMixedExponentBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_small_product)
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix_of_scale)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_support_at_twenty)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_at_twenty)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11TwoLargeNonbinaryFromBudget (two_large_nonbinary_of_budget)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11TwoAnchorPrimes (two_anchor_primes)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_quotient_two_factor_bounds)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 22000

/-- With at most seven large exteriors, the mixed denominator bound
depends only on their count and the product of the small exteriors. -/
theorem core45_mixed_denominators_lt_of_small_product {n b M scale : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let D := insert (2 ^ padicValNat 2 n) (insert (11 ^ n.factorization 11) G)
    G.card ≤ 7 → (∏ p ∈ S, p) ≤ M → 1022 * (10 ^ 194 * M) < scale →
      ∀ p ∈ D, p < scale ^ (2 ^ (G.card + 1)) := by
  intro P T S G D hG hSProd hScale p hp
  obtain ⟨hCard, hPos, hR, hDen, hBalance⟩ :=
    core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hSProd
  change D.card = G.card + 2 at hCard
  obtain ⟨U, hUD, hUCard, hUSmall, _⟩ :=
    exists_mixed_denominator_prefix_of_scale (k := G.card + 2) (show D.card ≤ 9 by omega)
      hCard.ge hPos hR ((Nat.mul_le_mul_left 1022 hDen).trans_lt hScale) hBalance
  have hU : U = D := Finset.eq_of_subset_of_card_le hUD (hCard.trans_le hUCard.ge)
  simpa only [show G.card + 2 - 1 = G.card + 1 by omega] using hUSmall p (hU.symm ▸ hp)

private theorem small_successor_sum_le {S : Finset ℕ} {M K size : ℕ} (hSize : S.card ≤ size)
    (hPos : ∀ p ∈ S, 0 < p) (hProd : (∏ p ∈ S, p) ≤ M) (hCut : 2 ^ size * M < 2 ^ (K + 1)) :
    (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ K := by
  let A := ∏ p ∈ S, (p + 1)
  let w := ∑ p ∈ S, padicValNat 2 (p + 1)
  have hDiv : (2 : ℕ) ^ w ∣ A := by
    dsimp only [w, A]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pow_padicValNat_dvd
  have hUpper : A < 2 ^ (K + 1) := calc
    _ ≤ ∏ p ∈ S, 2 * p := Finset.prod_le_prod' fun p hp => by have := hPos p hp; omega
    _ = 2 ^ S.card * ∏ p ∈ S, p := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ 2 ^ size * M := Nat.mul_le_mul (Nat.pow_le_pow_right Nat.zero_lt_two hSize) hProd
    _ < _ := hCut
  change w ≤ K
  by_contra! hBig
  exact hUpper.not_ge ((Nat.pow_le_pow_right Nat.zero_lt_two (by omega : K + 1 ≤ w)).trans
    (Nat.le_of_dvd (Finset.prod_pos fun p _ => Nat.succ_pos p) hDiv))

/-- The first mixed denominators are incompatible with two large nonbinary
anchors, two large Sophie factors, and a large binary seed power. -/
theorem core45_at_twenty_binary_lt_of_small_product {n b count M scale smallWeight largeWeight cut : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    5 ≤ count → count ≤ 6 → T.card ≤ 20 → G.card = count → (∏ p ∈ S, p) ≤ M →
    1022 * (10 ^ 194 * M) < scale →
    2 ^ (20 - count) * M < 2 ^ (smallWeight + 1) →
    scale ^ (2 ^ (count - 3)) + 1 < 2 ^ (largeWeight + 1) →
    379 + smallWeight + count + 4 * largeWeight < cut →
    379 + smallWeight + count + 3 * largeWeight + (cut / 4 + 6) ≤ cut →
    5 * (M * (scale ^ (2 ^ (count - 3))) ^ (count - 3)) < 2 ^ (2 * (cut / 4)) →
    padicValNat 2 n < cut := by
  intro P T S G hCountLo hCountHi hCount hG hSProd hScale hSmallPow hLargePow hMass hHeavy hBlockPow
  let m := padicValNat 2 n
  let e := n.factorization 11
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let L := scale ^ (2 ^ (count - 3))
  have hLPos : 0 < L := Nat.pow_pos ((Nat.zero_le _).trans_lt hScale)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change m < cut
  by_contra! hmHi
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSCard : S.card ≤ 20 - count := by omega
  obtain ⟨hCard, hPos, hR, hDen, hBalance⟩ :=
    core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hSProd
  change D.card = G.card + 2 at hCard
  have hDCard : D.card = count + 2 := by omega
  obtain ⟨U, hUD, hUCard, hUSmall, _⟩ :=
    exists_mixed_denominator_prefix_of_scale (k := count - 2) (show D.card ≤ 9 by omega)
      (show count - 2 ≤ D.card by omega) hPos hR
      ((Nat.mul_le_mul_left 1022 hDen).trans_lt hScale) hBalance
  have hUFloor (p : ℕ) (hp : p ∈ U) : p < L := by
    simpa only [L, show count - 2 - 1 = count - 3 by omega] using hUSmall p hp
  obtain ⟨hP, hEq, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hVal := exterior_binary_weight hP hEq hm4 he4 hb hCP
  change m = (∑ p ∈ T, w p) + 379 at hVal
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (hTP hp)).1
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := hPrimeT p (hGT hp)
  have hSplit : T \ S = G := by
    ext p
    simp only [G, S, Finset.mem_sdiff, Finset.mem_filter, ← not_le]
    tauto
  have hNoB (p : ℕ) (hp : p ∈ N) : ¬ p ∣ 2 ^ m + 1 := (Finset.mem_filter.mp hp).2.1
  have hXRaw : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hBCard : 2 ≤ B.card :=
    (core45_binary_support_at_twenty h hS hm4 he4 hb hCore hCount).2 (show 3 ≤ G.card by omega)
  have hNCard : N.card ≤ 4 := by
    have hSub : N ⊆ G \ B := fun p hp =>
      Finset.mem_sdiff.mpr ⟨hNG hp, fun hpB => hNoB p hp ((Finset.mem_filter.mp hpB).2.trans hXRaw)⟩
    have hCard := Finset.card_le_card hSub
    rw [Finset.card_sdiff_of_subset hBG, hG] at hCard
    omega
  have hNNonempty : N.Nonempty := (core45_nonseed_at_twenty h hS hm4 he4 hb hCore hCount).1
  have hSWeight : (∑ p ∈ S, w p) ≤ smallWeight :=
    small_successor_sum_le hSCard (fun p hp => (hPrimeT p (hST hp)).pos) hSProd hSmallPow
  have hSeedWeight (p : ℕ) (hp : p ∈ G \ N) : w p = 1 := by
    obtain ⟨hpG, hpOut⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hTP (hGT hpG))
    by_cases hpBinary : p ∣ 2 ^ m + 1
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpBinary
    have hpEleven : p ∣ 1 + 11 ^ e := by
      by_contra hNoEleven
      exact hpOut (Finset.mem_filter.mpr ⟨hpG, hpBinary, hNoEleven⟩)
    exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
      (by simpa only [Nat.add_comm] using hpEleven)
  have hSeedTotal : (∑ p ∈ G \ N, w p) ≤ count := calc
    _ = ∑ _p ∈ G \ N, (1 : ℕ) := Finset.sum_congr rfl hSeedWeight
    _ = (G \ N).card := by simp
    _ ≤ count := (Finset.card_le_card Finset.sdiff_subset).trans_eq hG
  have hBudget : m ≤ (379 + smallWeight + count) + ∑ p ∈ N, w p := by
    rw [← Finset.sum_sdiff hST, hSplit, ← Finset.sum_sdiff hNG] at hVal
    omega
  have hLight (p : ℕ) (hp : p ≤ L) : padicValNat 2 (p + 1) ≤ largeWeight :=
    binary_weight_le_of_bound (Nat.lt_succ_of_le hp) hLargePow
  obtain ⟨R, hRG, hRCard, hRBig, hRNoBinary⟩ :=
    two_large_nonbinary_of_budget (K := largeWeight) (L := L) hm4 hmLo
      hNG hNCard hNNonempty hBudget hLight (hMass.trans_le hmHi) (by omega) hPrimeG hNoB
      (fun _ hp => core45_large_nonseed_has_successor_supplier h hS hb hCore hp)
  have hSlots : ((T \ S) \ R).card ≤ (count - 3) + 1 := by
    simp only [hSplit, Finset.card_sdiff_of_subset hRG, hG, hRCard]
    omega
  obtain ⟨A, J, hBlocks, hALo, hJLo, _, _⟩ :=
    binary_quotient_two_factor_bounds hm4 (by omega)
  change X = A * J at hBlocks
  have hXY : X * Y ∣ ∏ p ∈ T, p :=
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hAB : A * J ∣ ∏ p ∈ T, p := hBlocks ▸ (dvd_mul_right X Y).trans hXY
  have hRNoAB (p : ℕ) (hp : p ∈ R) : ¬ p ∣ A * J := by
    rw [← hBlocks]
    exact fun hd => hRNoBinary p hp (hd.trans hXRaw)
  have hBlock {J : ℕ} (hJ : (2 : ℕ) ^ (2 * (m / 4)) ≤ 5 * J) :
      M * L ^ (count - 3) < J := by
    apply Nat.lt_of_mul_lt_mul_left (a := 5)
    exact (hBlockPow.trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))).trans_le hJ
  obtain ⟨H, hH, hHCard, hHBig⟩ := two_anchor_primes (K := count - 3) hPrimeT hST hAB hRNoAB
    hSlots hSProd hLPos (hBlock hALo) (hBlock hJLo)
  rw [hSplit] at hH
  have hRH : Disjoint R H := Finset.disjoint_left.mpr fun p hpR hpH =>
    (Finset.mem_sdiff.mp (hH hpH)).2 hpR
  have hRHG : R ∪ H ⊆ G := Finset.union_subset hRG (hH.trans Finset.sdiff_subset)
  have hRHBig (p : ℕ) (hp : p ∈ R ∪ H) : L < p :=
    (Finset.mem_union.mp hp).elim (hRBig p) (hHBig p)
  have hTwoG : (2 : ℕ) ^ m ∉ G := by
    intro hp
    have hPow := ((Nat.Prime.pow_eq_iff (a := 2) (k := m) (hPrimeG _ hp)).mp rfl).2
    omega
  have hMPos : 0 < M := (Finset.prod_pos fun p hp => (hPrimeT p (hST hp)).pos).trans_le hSProd
  have hTwoBig : L < (2 : ℕ) ^ m := calc
    _ = L ^ 1 := (pow_one L).symm
    _ ≤ L ^ (count - 3) := Nat.pow_le_pow_right hLPos (by omega)
    _ ≤ M * L ^ (count - 3) := Nat.le_mul_of_pos_left _ hMPos
    _ ≤ 5 * (M * L ^ (count - 3)) := Nat.le_mul_of_pos_left _ (by decide)
    _ < (2 : ℕ) ^ (2 * (cut / 4)) := hBlockPow
    _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  let V := insert (2 ^ m) (R ∪ H)
  have hGD : G ⊆ D := fun p hp => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
  have hVD : V ⊆ D := Finset.insert_subset (Finset.mem_insert_self _ _) (hRHG.trans hGD)
  have hVCard : V.card = 5 := by
    rw [show V = insert (2 ^ m) (R ∪ H) from rfl,
      Finset.card_insert_of_notMem (fun h => hTwoG (hRHG h)),
      Finset.card_union_of_disjoint hRH, hRCard, hHCard]
  have hVU : Disjoint V U := Finset.disjoint_left.mpr fun p hpV hpU => by
    have hpBig : L < p :=
      (Finset.mem_insert.mp hpV).elim (fun h => h.symm ▸ hTwoBig) (hRHBig p)
    exact hpBig.not_ge (hUFloor p hpU).le
  have hTooMany := Finset.card_le_card (Finset.union_subset hVD hUD)
  rw [Finset.card_union_of_disjoint hVU, hVCard, hUCard, hDCard] at hTooMany
  omega

#print axioms core45_mixed_denominators_lt_of_small_product
#print axioms core45_at_twenty_binary_lt_of_small_product

end OMA.Erdos1052Z11AtTwentyMixedExponentBounds
