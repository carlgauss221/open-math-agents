import Erdos1052Z11NineTwoNonseedSophieLowEleven
import Erdos1052Z11NineSophieSecondWeightResidues
import Erdos1052Z11NineSophieSecondWeightFactor
import Erdos1052Z11NineSophieTripleDifference
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieTripleFactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineSingleEleven6500Cut (core45_nine_two_nonseeds_binary_lower_after_eleven_cut)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (divisor_prime_factors_of_prime_product raw_sophie_block_scale)
open OMA.Erdos1052Z11NineTwoNonseedSophieLowEleven (core45_nine_two_nonseeds_sophie_low_eleven_factors)
open OMA.Erdos1052Z11NineSophieSecondWeightResidues (sophie_raw_second_weight_gap)
open OMA.Erdos1052Z11NineSophieSecondWeightFactor (second_eleven_prime_factor_of_sophie_gap)
open OMA.Erdos1052Z11NineSophieTripleDifference (sophie_low_pair_product_lt)
open OMA.Erdos1052Z11NineTwoNonseedLowBinaryFactorCut (core45_nine_two_nonseed_binary_successor_cofactor)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 12000

private theorem prime_factor_card_ge_three {Q p q : ℕ}
    (hp : p ∈ Q.primeFactors) (hq : q ∈ Q.primeFactors) (hne : p ≠ q)
    (hProd : (∏ x ∈ Q.primeFactors, x) = Q) (hLt : p * q < Q) :
    3 ≤ Q.primeFactors.card := by
  classical
  have hPair : ({p, q} : Finset ℕ) ⊆ Q.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩
  by_contra! hCard
  have hTwo : Q.primeFactors.card ≤ ({p, q} : Finset ℕ).card := by
    rw [Finset.card_pair hne]
    omega
  have hEq : Q.primeFactors = {p, q} := (Finset.eq_of_subset_of_card_le hPair hTwo).symm
  rw [hEq, Finset.prod_pair hne] at hProd
  exact hLt.ne hProd

private theorem third_prime_factor {Q p q : ℕ}
    (hp : p ∈ Q.primeFactors) (hq : q ∈ Q.primeFactors) (hpq : p ≠ q)
    (hCard : Q.primeFactors.card = 3) (hProd : (∏ x ∈ Q.primeFactors, x) = Q) :
    ∃ r ∈ Q.primeFactors, p ≠ r ∧ q ≠ r ∧ Q = p * q * r := by
  classical
  let W := Q.primeFactors \ ({p, q} : Finset ℕ)
  have hPair : ({p, q} : Finset ℕ) ⊆ Q.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩
  have hW : W.card = 1 := by
    change (Q.primeFactors \ {p, q}).card = 1
    rw [Finset.card_sdiff_of_subset hPair, hCard, Finset.card_pair hpq]
  obtain ⟨r, hWSet⟩ := Finset.card_eq_one.mp hW
  have hrW : r ∈ W := hWSet.symm ▸ Finset.mem_singleton_self r
  have ⟨hr, hrOther⟩ := Finset.mem_sdiff.mp hrW
  have hpr : p ≠ r := fun h => hrOther (h ▸ Finset.mem_insert_self p {q})
  have hqr : q ≠ r := fun h => hrOther (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
  have hInside : ({p, q, r} : Finset ℕ) ⊆ Q.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨hp, Finset.insert_subset_iff.mpr ⟨hq, Finset.singleton_subset_iff.mpr hr⟩⟩
  have hThree : ({p, q, r} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.mpr ⟨p, q, r, hpq, hpr, hqr, rfl⟩
  have hEq : Q.primeFactors = {p, q, r} :=
    (Finset.eq_of_subset_of_card_le hInside (by rw [hCard, hThree])).symm
  have hpOut : p ∉ ({q, r} : Finset ℕ) := by simp [hpq, hpr]
  rw [hEq, Finset.prod_insert hpOut, Finset.prod_pair hqr] at hProd
  exact ⟨r, hr, hpr, hqr, hProd.symm.trans (Nat.mul_assoc _ _ _).symm⟩

/-- In the one-eleven, two-nonseed case each Sophie block is a product
of exactly three distinct primes, with two controlled successor valuations. -/
theorem core45_nine_two_nonseeds_sophie_triples {n b : ℕ}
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
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 2 →
      ∀ sign : Bool,
        let Q := if sign then plusBlock (m / 2) else minusBlock (m / 2)
        ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B,
          p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ padicValNat 11 (p + 1) ≤ 3 ∧
            padicValNat 11 (q + 1) ≤ 498 ∧ Q = p * q * r := by
  intro P T G m e X Y B E N hCount hNine hOne hTwo
  let u := m / 2
  have hmLo : 19646 ≤ m :=
    (core45_nine_two_nonseeds_binary_lower_after_eleven_cut h hS hm4 he4 hb hCore hCount hNine hOne hTwo).1
  have hmHi := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).1
  change m ≤ (if G.card = 9 then 213670 else 394346) at hmHi
  rw [if_pos hNine] at hmHi
  change m % 4 = 2 at hm4
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huLo : 9823 ≤ u := by dsimp only [u]; omega
  have huHi : u ≤ 106835 := by dsimp only [u]; omega
  have huEnough : 2503 ≤ u := (by decide : 2503 ≤ 9823).trans huLo
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hProduct : (∏ p ∈ B, p) = X :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hPrimes (p : ℕ) (hp : p ∈ B) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp))).1))
  have hProductU : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact hProduct
  obtain ⟨hBlocks, hPlusPos, hMinusPos⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  have hDvd (sign : Bool) : Q sign ∣ ∏ p ∈ B, p := by
    rw [hProductU, ← hBlocks]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hData (sign : Bool) :
      (Q sign).primeFactors ⊆ B ∧ (∏ p ∈ (Q sign).primeFactors, p) = Q sign :=
    divisor_prime_factors_of_prime_product hPrimes (hDvd sign)
  have hTwoLow (sign : Bool) :
      ∃ p ∈ (Q sign).primeFactors, ∃ q ∈ (Q sign).primeFactors,
        p ≠ q ∧ padicValNat 11 (p + 1) ≤ 3 ∧ padicValNat 11 (q + 1) ≤ 498 ∧ p * q < Q sign := by
    obtain ⟨p, hp, hpDiv, hpWeight, hpCut, _, _⟩ :=
      core45_nine_two_nonseeds_sophie_low_eleven_factors h hS hm4 he4 hb hCore hCount hNine hOne hTwo sign
    have hGap := sophie_raw_second_weight_gap huLo huHi huOdd sign
    obtain ⟨q, hq, hqDiv, hqp, hqWeight⟩ :=
      second_eleven_prime_factor_of_sophie_gap huOdd huEnough hProductU hPrimes sign hp hpDiv hpCut hGap
    obtain ⟨j, hj, D, _, hEq, hBound, _⟩ :=
      core45_nine_two_nonseed_binary_successor_cofactor h hS hm4 he4 hb hCore hCount hNine hOne hTwo hq
    have hqCut : q ≤ 2 * 11 ^ 498 * 10 ^ 508 := calc
      _ ≤ q + 1 := Nat.le_succ _
      _ = 2 * 11 ^ j * ∏ x ∈ D, x := hEq
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (hj.trans hqWeight))) hBound
    obtain ⟨c, hc, hScale⟩ := raw_sophie_block_scale huOdd sign
    have hSize : p * q < Q sign :=
      sophie_low_pair_product_lt huLo huOdd sign hc hScale hpCut.le hqCut
    have hNonzero : Q sign ≠ 0 := (Nat.zero_lt_of_lt hSize).ne'
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hPrimes p hp, hpDiv, hNonzero⟩,
      q, Nat.mem_primeFactors.mpr ⟨hPrimes q hq, hqDiv, hNonzero⟩,
      hqp.symm, hpWeight, hqWeight, hSize⟩
  have hLower (sign : Bool) : 3 ≤ (Q sign).primeFactors.card := by
    obtain ⟨p, hp, q, hq, hpq, _, _, hSize⟩ := hTwoLow sign
    exact prime_factor_card_ge_three hp hq hpq (hData sign).2 hSize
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
    intro p hpPlus hpMinus
    have hD := mul_dvd_mul (Nat.mem_primeFactors.mp hpPlus).2.1 (Nat.mem_primeFactors.mp hpMinus).2.1
    change p * p ∣ plusBlock u * minusBlock u at hD
    rw [hBlocks, ← hProductU] at hD
    exact (Nat.squarefree_iff_prime_squarefree.mp hSquare p (Nat.mem_primeFactors.mp hpPlus).1) hD
  have hPartition := (core45_at_twenty_seed_counts_of_six_large
    h hS hm4 he4 hb hCore hCount (show 6 ≤ G.card by omega)).2.2.1
  change B.card + E.card + N.card = G.card at hPartition
  have hBCard : B.card = 6 := by omega
  have hSum : (Q true).primeFactors.card + (Q false).primeFactors.card = 6 := by
    rw [← Finset.card_union_of_disjoint hDisjoint, hUnion, hBCard]
  have hExact (sign : Bool) : (Q sign).primeFactors.card = 3 := by
    have hPos := hLower true
    have hNeg := hLower false
    cases sign <;> omega
  intro sign
  obtain ⟨p, hp, q, hq, hpq, hpWeight, hqWeight, _⟩ := hTwoLow sign
  obtain ⟨r, hr, hpr, hqr, hEq⟩ := third_prime_factor hp hq hpq (hExact sign) (hData sign).2
  have hSubset := (hData sign).1
  exact ⟨p, hSubset hp, q, hSubset hq, r, hSubset hr, hpq, hpr, hqr, hpWeight, hqWeight, hEq⟩

#print axioms core45_nine_two_nonseeds_sophie_triples

end OMA.Erdos1052Z11NineSophieTripleFactors
