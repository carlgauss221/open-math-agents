import Erdos1052Z11NineThreeDirectBinaryFloor
import Erdos1052Z11NineSophieExtendedResiduesForThree
import Erdos1052Z11NineSophiePairBudget
import Erdos1052Z11NineSophieTripleFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineExcludeThreeDirectNonseeds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineThreeDirectBinaryFloor (core45_nine_three_direct_binary_floor)
open OMA.Erdos1052Z11NineThreeDirectNonseedCofactors (core45_nine_no_large_from_binary_if_all_nonseeds_supplied)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieLowElevenFactor
  (divisor_prime_factors_of_prime_product low_eleven_prime_factor_of_sophie_residue raw_sophie_block_scale)
open OMA.Erdos1052Z11NineSophieSecondWeightFactor (second_eleven_prime_factor_of_sophie_gap)
open OMA.Erdos1052Z11NineSophieExtendedResiduesForThree
open OMA.Erdos1052Z11NineSophiePairBudget (core45_nine_free_small_product_cap core45_nine_two_low_binary_factor_product)
open OMA.Erdos1052Z11FarBinarySuccessorProductsWithoutLarge (core45_binary_successor_cofactor_without_large)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private prime_factor_card_ge_three from Erdos1052Z11NineSophieTripleFactors

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 10000

private theorem low_pair_product_scale :
    (5 : ℕ) * (4 * 11 ^ 501 * 10 ^ 508) < 2 ^ 4156 := by
  decide +kernel

private theorem sophie_block_gt_low_pair_cap {u : ℕ} (hu : 4157 ≤ u) (hOdd : Odd u)
    (sign : Bool) : (4 : ℕ) * 11 ^ 501 * 10 ^ 508 < (if sign then plusBlock u else minusBlock u) := by
  let Q := if sign then plusBlock u else minusBlock u
  let R := if sign then sophiePlus u else sophieMinus u
  have hFloor : (2 : ℕ) ^ (u - 1) ≤ R := by
    cases sign
    · change (2 : ℕ) ^ (u - 1) ≤ sophieMinus u
      have hTop : (2 : ℕ) ^ u = 2 ^ (u - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ u)]
      have hMid : (2 : ℕ) ^ ((u + 1) / 2) ≤ 2 ^ (u - 1) :=
        Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      unfold sophieMinus
      omega
    · change (2 : ℕ) ^ (u - 1) ≤ sophiePlus u
      unfold sophiePlus
      exact (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le _ _)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  obtain ⟨c, hc, hScale⟩ := raw_sophie_block_scale hOdd sign
  change R = c * Q at hScale
  have h5 : R ≤ 5 * Q := hScale.trans_le (Nat.mul_le_mul_right _ (by omega : c ≤ 5))
  have hPower : (2 : ℕ) ^ 4156 ≤ 2 ^ (u - 1) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  exact Nat.lt_of_mul_lt_mul_left (low_pair_product_scale.trans_le ((hPower.trans hFloor).trans h5))

private theorem small_eleven_factor_cut :
    (2 : ℕ) * 11 ^ 3 * 10 ^ 508 < 10 ^ 512 := by
  decide +kernel

/-- The only large eleven factor cannot supply all three large
nonseeds when there are nine large exteriors. -/
theorem core45_nine_three_direct_nonseeds_impossible {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let _B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 3 →
      ¬ ∀ x ∈ N, x ∣ Y + 1 := by
  intro P T G m e X Y B E N hCount hNine hOne hThree hAll
  let u := m / 2
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  have hmLo : 8314 ≤ m :=
    core45_nine_three_direct_binary_floor h hS hm4 he4 hb hCore hCount hNine hOne hThree hAll
  have hmHi := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).1
  change m ≤ (if G.card = 9 then 213670 else 394346) at hmHi
  rw [if_pos hNine] at hmHi
  change m % 4 = 2 at hm4
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huLo : 4157 ≤ u := by dsimp only [u]; omega
  have huHi : u ≤ 106835 := by dsimp only [u]; omega
  have huEnough : 2503 ≤ u := (by decide : 2503 ≤ 4157).trans huLo
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hIndex := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have hProduct : (∏ p ∈ B, p) = X :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hProductU : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact hProduct
  have hPrimes (p : ℕ) (hp : p ∈ B) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp))).1))
  obtain ⟨hBlocks, hPlusPos, hMinusPos⟩ :=
    normalized_sophie_blocks_large_product huOdd huEnough
  have hDiv (sign : Bool) : Q sign ∣ ∏ p ∈ B, p := by
    rw [hProductU, ← hBlocks]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hNoLarge (p : ℕ) (hp : p ∈ B) : ∀ x ∈ G, ¬ x ∣ p + 1 :=
    core45_nine_no_large_from_binary_if_all_nonseeds_supplied
      h hS hm4 he4 hb hCore hCount hNine hOne hAll hp
  have hEach (sign : Bool) : 3 ≤ (Q sign).primeFactors.card := by
    have hSmallResidue := sophie_three_half_index_avoids_raw_residue hIndex huLo huHi huOdd sign
    obtain ⟨p, hp, hpDiv, hpVal⟩ :=
      low_eleven_prime_factor_of_sophie_residue huOdd huEnough hProductU hPrimes sign hSmallResidue
    obtain ⟨j, hj, D, hD, hpSucc⟩ :=
      core45_binary_successor_cofactor_without_large h hS hm4 he4 hb hCore hp (hNoLarge p hp)
    have hDProd := core45_nine_free_small_product_cap h hS hm4 he4 hb hCore
      hCount hNine D hD
    have hPow : (11 : ℕ) ^ j ≤ 11 ^ 3 :=
      Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (hj.trans hpVal)
    have hpCut : p < 10 ^ 512 := calc
      _ ≤ p + 1 := Nat.le_succ _
      _ = 2 * 11 ^ j * ∏ x ∈ D, x := hpSucc
      _ ≤ 2 * 11 ^ 3 * 10 ^ 508 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hPow) hDProd
      _ < _ := small_eleven_factor_cut
    have hGap := sophie_three_raw_second_weight_gap huLo huHi huOdd sign
    obtain ⟨q, hq, hqDiv, hqp, hqVal⟩ :=
      second_eleven_prime_factor_of_sophie_gap huOdd huEnough hProductU hPrimes sign hp hpDiv hpCut hGap
    have hPair := core45_nine_two_low_binary_factor_product h hS hm4 he4 hb hCore hCount hNine
      hp hq hqp.symm (hNoLarge p hp) (hNoLarge q hq) hpVal hqVal
    have hLt : p * q < Q sign := hPair.trans_lt (sophie_block_gt_low_pair_cap huLo huOdd sign)
    have hNZ : Q sign ≠ 0 := (Nat.zero_lt_of_lt hLt).ne'
    have hpFactor := Nat.mem_primeFactors.mpr ⟨hPrimes p hp, hpDiv, hNZ⟩
    have hqFactor := Nat.mem_primeFactors.mpr ⟨hPrimes q hq, hqDiv, hNZ⟩
    have hProd := (divisor_prime_factors_of_prime_product hPrimes (hDiv sign)).2
    exact prime_factor_card_ge_three hpFactor hqFactor hqp.symm hProd hLt
  have hUnion : (Q true).primeFactors ∪ (Q false).primeFactors = B := by
    change (plusBlock u).primeFactors ∪ (minusBlock u).primeFactors = B
    rw [← Nat.primeFactors_mul (Nat.zero_lt_of_lt hPlusPos).ne' (Nat.zero_lt_of_lt hMinusPos).ne',
      hBlocks, ← hProductU, Nat.primeFactors_prod hPrimes]
  have hSquare : Squarefree (∏ p ∈ B, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hPrimes p hp).squarefree
    intro p hp q hq hpq
    apply Nat.coprime_iff_isRelPrime.mp
    exact (hPrimes p hp).coprime_iff_not_dvd.mpr fun hd =>
      hpq ((Nat.prime_dvd_prime_iff_eq (hPrimes p hp) (hPrimes q hq)).mp hd)
  have hDisjoint : Disjoint (Q true).primeFactors (Q false).primeFactors := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    have hD := mul_dvd_mul (Nat.mem_primeFactors.mp hp).2.1 (Nat.mem_primeFactors.mp hq).2.1
    change p * p ∣ plusBlock u * minusBlock u at hD
    rw [hBlocks, ← hProductU] at hD
    exact (Nat.squarefree_iff_prime_squarefree.mp hSquare p (Nat.mem_primeFactors.mp hp).1) hD
  have hPartition := (core45_at_twenty_seed_counts_of_six_large
    h hS hm4 he4 hb hCore hCount (show 6 ≤ G.card by omega)).2.2.1
  change B.card + E.card + N.card = G.card at hPartition
  have hBCard : B.card = 5 := by omega
  have hSum : (Q true).primeFactors.card + (Q false).primeFactors.card = 5 := by
    rw [← Finset.card_union_of_disjoint hDisjoint, hUnion, hBCard]
  have hPThree := hEach true
  have hMThree := hEach false
  omega

#print axioms core45_nine_three_direct_nonseeds_impossible

end OMA.Erdos1052Z11NineExcludeThreeDirectNonseeds
