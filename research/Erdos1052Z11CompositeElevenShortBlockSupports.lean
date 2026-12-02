import Erdos1052Z11CompositeElevenShortBlocks
import Erdos1052Z11CompositeElevenLargeSupportAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CompositeElevenShortBlockSupports

open scoped BigOperators
open OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty (seedAt squareHalfIndices)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty
  (compositeElevenHalfIndicesAtTwenty composite_eleven_half_indices_at_twenty_range)
open OMA.Erdos1052Z11CompositeElevenShortBlocks
  (compositeElevenShortBlockIndices seedAt_not_prime_of_mem_composite_short_indices)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private seedPairs seed_pairs_cover seed_pairs_checked validSeedPair
  from Erdos1052Z11CompositeElevenSeedPairsAtTwenty
open private seed_at_lower seed_at_le_pow seed_at_mono seed_pair_index_sum_le seed_power_le_3010
  from Erdos1052Z11CompositeElevenLargeSupportAtTwenty

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 6500

private theorem short_factor_pair_data {t : ℕ} (ht : t ∈ compositeElevenHalfIndicesAtTwenty) :
    ∃ i j : ℕ, i ∈ compositeElevenShortBlockIndices ∧ j ∈ compositeElevenShortBlockIndices ∧
      Odd i ∧ Odd j ∧ 191 ≤ i ∧ 191 ≤ j ∧ i ≤ 1287 ∧ j ≤ 1287 ∧
      t = i * j ∧ (i ≠ j → (seedAt i).Coprime (seedAt j)) ∧
      (i = j → t ∈ squareHalfIndices) ∧ (t ∈ squareHalfIndices → i ≤ 457) ∧
      (t ≤ 83000 → i + j ≤ 625) := by
  rw [← seed_pairs_cover] at ht
  obtain ⟨⟨i,j⟩,hIJ,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  have hCheck : seedPairs.all (fun row => decide
      (row.1 ∈ compositeElevenShortBlockIndices ∧ row.2 ∈ compositeElevenShortBlockIndices ∧
        (row.1 * row.2 ∈ squareHalfIndices → row.1 ≤ 457) ∧
        (row.1 * row.2 ≤ 83000 → row.1 + row.2 ≤ 625))) = true := by
    decide +kernel
  obtain ⟨hi,hj,hiSquare,hShort⟩ :
      i ∈ compositeElevenShortBlockIndices ∧ j ∈ compositeElevenShortBlockIndices ∧
        (i * j ∈ squareHalfIndices → i ≤ 457) ∧ (i * j ≤ 83000 → i + j ≤ 625) :=
    of_decide_eq_true (List.all_eq_true.mp hCheck (i,j) hIJ)
  obtain ⟨hiOdd,hjOdd,hiLo,hjLo,hiHi,hjHi,hCoprime,hSquare⟩ : validSeedPair (i,j) :=
    of_decide_eq_true (List.all_eq_true.mp seed_pairs_checked (i,j) hIJ)
  exact ⟨i,j,hi,hj,hiOdd,hjOdd,hiLo,hjLo,hiHi,hjHi,rfl,hCoprime,hSquare,hiSquare,hShort⟩

private theorem short_block_dvd {i t : ℕ} (hiOdd : Odd i) (htOdd : Odd t) (hi : i ∣ t) :
    seedAt i ∣ seedAt t := by
  have hi4 : 2 * i % 4 = 2 := by have := Nat.odd_iff.mp hiOdd; omega
  have ht4 : 2 * t % 4 = 2 := by have := Nat.odd_iff.mp htOdd; omega
  have h122 : 122 ∣ 1 + (11 : ℕ) ^ (2 * i) := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index (a := 11) hi4 (by decide : Odd 1) (one_dvd _))
  have hRaw : 1 + (11 : ℕ) ^ (2 * i) ∣ 1 + 11 ^ (2 * t) := by
    simpa only [Nat.add_comm 1] using
      pow_add_one_dvd_of_odd_index (a := 11) ht4 hiOdd (hi.mul_left 2)
  exact Nat.div_dvd_div h122 hRaw

private theorem nonprime_block_support_has_at_least_two {E : Finset ℕ} {q : ℕ}
    (hPrime : ∀ p ∈ E, p.Prime) (hDvd : q ∣ ∏ p ∈ E, p)
    (hLo : 1 < q) (hComp : ¬ q.Prime) : 2 ≤ (E.filter (fun d => d ∣ q)).card := by
  let U := E.filter (fun d => d ∣ q)
  have hProd : (∏ p ∈ U, p) = q := prime_divisor_filter_product_eq hPrime hDvd
  change 2 ≤ U.card
  by_contra! hFew
  have hCases : U.card = 0 ∨ U.card = 1 := by omega
  rcases hCases with hZero | hOne
  · rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty] at hProd
    omega
  · obtain ⟨p,hSingle⟩ := Finset.card_eq_one.mp hOne
    have hpU : p ∈ U := hSingle.symm ▸ Finset.mem_singleton_self p
    rw [hSingle,Finset.prod_singleton] at hProd
    exact hComp (hProd ▸ hPrime p (Finset.mem_filter.mp hpU).1)

private theorem short_block_union_lt_full_card {E F : Finset ℕ} {q : ℕ}
    (hSub : F ⊆ E) (hProduct : (∏ p ∈ E, p) = q)
    (hShort : (∏ p ∈ F, p) < q) : F.card < E.card := by
  by_contra! hFew
  have hEq := Finset.eq_of_subset_of_card_le hSub hFew
  exact hShort.ne (hEq.symm ▸ hProduct)

/-- The exponent bound supplied by the factorization of the short blocks. -/
def shortBlockRankExponent (t : ℕ) : ℕ :=
  if t ∈ squareHalfIndices then 914 else if t ≤ 83000 then 1250 else 2890

private theorem short_block_rank_power_le_3010 (t : ℕ) :
    (11 : ℕ) ^ shortBlockRankExponent t ≤ (10 : ℕ) ^ 3010 := by
  have hRank : shortBlockRankExponent t ≤ 2890 := by
    unfold shortBlockRankExponent
    split
    · decide
    · split <;> decide
  exact (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hRank).trans
    (seed_power_le_3010 (i := 1445) (by decide))

/-- The short blocks give a proper subset of normalized seed factors
with a product bound from the factor indices. -/
theorem composite_eleven_short_block_rank_subset {E : Finset ℕ} {t : ℕ}
    (hPrime : ∀ p ∈ E, p.Prime) (hProduct : (∏ p ∈ E, p) = seedAt t)
    (ht : t ∈ compositeElevenHalfIndicesAtTwenty) :
    ∃ F ⊆ E, (if t ∈ squareHalfIndices then 2 else 4) ≤ F.card ∧
      F.card < E.card ∧ (∏ p ∈ F, p) ≤ (11 : ℕ) ^ shortBlockRankExponent t := by
  obtain ⟨i,j,hiMem,hjMem,hiOdd,hjOdd,hiLo,hjLo,_,_,hEq,hCoprime,hSquare,hiSquare,hShort⟩ :=
    short_factor_pair_data ht
  have htOdd : Odd t := hEq.symm ▸ hiOdd.mul hjOdd
  have hiDvd : i ∣ t := ⟨j,hEq⟩
  have hA : seedAt i ∣ ∏ p ∈ E, p := hProduct.symm ▸ short_block_dvd hiOdd htOdd hiDvd
  let A := E.filter fun p => p ∣ seedAt i
  have hProdA : (∏ p ∈ A, p) = seedAt i := prime_divisor_filter_product_eq hPrime hA
  have hTwoA : 2 ≤ A.card := nonprime_block_support_has_at_least_two hPrime hA
    ((by decide +kernel : 1 ≤ (10 : ℕ) ^ 361).trans_lt (seed_at_lower hiLo))
    (seedAt_not_prime_of_mem_composite_short_indices hiMem)
  obtain ⟨htLo,htHi⟩ := composite_eleven_half_indices_at_twenty_range t ht
  have hLowerSeed : (10 : ℕ) ^ 3010 < seedAt t :=
    (by decide +kernel : (10 : ℕ) ^ 3010 < seedAt 3000).trans_le (seed_at_mono (by omega))
  by_cases htSquare : t ∈ squareHalfIndices
  · have hExp : 2 * i ≤ shortBlockRankExponent t := by
      rw [shortBlockRankExponent, if_pos htSquare]
      exact Nat.mul_le_mul_left 2 (hiSquare htSquare)
    have hBound : (∏ p ∈ A, p) ≤ (11 : ℕ) ^ shortBlockRankExponent t :=
      hProdA.trans_le ((seed_at_le_pow i).trans (Nat.pow_le_pow_right (by decide) hExp))
    have hSubset : A ⊆ E := Finset.filter_subset _ _
    have hProper := (hBound.trans (short_block_rank_power_le_3010 t)).trans_lt hLowerSeed
    exact ⟨A,hSubset,(if_pos htSquare).symm ▸ hTwoA,
      short_block_union_lt_full_card hSubset hProduct hProper, hBound⟩
  have hDistinct : i ≠ j := fun heq => htSquare (hSquare heq)
  have hjDvd : j ∣ t := ⟨i,hEq.trans (Nat.mul_comm i j)⟩
  have hB : seedAt j ∣ ∏ p ∈ E, p := hProduct.symm ▸ short_block_dvd hjOdd htOdd hjDvd
  let B := E.filter fun p => p ∣ seedAt j
  have hProdB : (∏ p ∈ B, p) = seedAt j := prime_divisor_filter_product_eq hPrime hB
  have hTwoB : 2 ≤ B.card := nonprime_block_support_has_at_least_two hPrime hB
    ((by decide +kernel : 1 ≤ (10 : ℕ) ^ 361).trans_lt (seed_at_lower hjLo))
    (seedAt_not_prime_of_mem_composite_short_indices hjMem)
  have hDisjoint : Disjoint A B := Finset.disjoint_left.mpr fun p ha hb => by
    have hpOne := Nat.dvd_gcd (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    rw [(hCoprime hDistinct).gcd_eq_one] at hpOne
    exact (hPrime p (Finset.mem_filter.mp ha).1).ne_one (Nat.dvd_one.mp hpOne)
  have hCard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hDisjoint
  have hSubset : A ∪ B ⊆ E := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hSum := seed_pair_index_sum_le hiLo hjLo (hEq ▸ htHi)
  have hExp : 2 * (i + j) ≤ shortBlockRankExponent t := by
    rw [shortBlockRankExponent, if_neg htSquare]
    by_cases htSmall : t ≤ 83000
    · rw [if_pos htSmall]
      exact Nat.mul_le_mul_left 2 (hShort htSmall)
    · rw [if_neg htSmall]
      exact Nat.mul_le_mul_left 2 hSum
  have hBlockProduct : (∏ p ∈ A ∪ B, p) ≤ (11 : ℕ) ^ shortBlockRankExponent t := calc
    _ = seedAt i * seedAt j := by rw [Finset.prod_union hDisjoint,hProdA,hProdB]
    _ ≤ (11 : ℕ) ^ (2 * i) * 11 ^ (2 * j) :=
      Nat.mul_le_mul (seed_at_le_pow i) (seed_at_le_pow j)
    _ = 11 ^ (2 * (i + j)) := by rw [Nat.mul_add,pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hExp
  have hProper := (hBlockProduct.trans (short_block_rank_power_le_3010 t)).trans_lt hLowerSeed
  exact ⟨A ∪ B,hSubset,(if_neg htSquare).symm ▸ (show 4 ≤ (A ∪ B).card by omega),
    short_block_union_lt_full_card hSubset hProduct hProper, hBlockProduct⟩

/-- The short blocks contain at least two factors at a square half-index,
and at least four at a nonsquare half-index. Their product is bounded
and the normalized seed has another factor. -/
theorem composite_eleven_short_block_factor_subset {E : Finset ℕ} {t : ℕ}
    (hPrime : ∀ p ∈ E, p.Prime) (hProduct : (∏ p ∈ E, p) = seedAt t)
    (ht : t ∈ compositeElevenHalfIndicesAtTwenty) :
    ∃ F ⊆ E, (if t ∈ squareHalfIndices then 2 else 4) ≤ F.card ∧
      F.card < E.card ∧ (∏ p ∈ F, p) ≤ (10 : ℕ) ^ 3010 := by
  obtain ⟨F,hSub,hLo,hHi,hProd⟩ := composite_eleven_short_block_rank_subset hPrime hProduct ht
  exact ⟨F,hSub,hLo,hHi,hProd.trans (short_block_rank_power_le_3010 t)⟩

/-- A nonsquare composite half-index whose normalized seed is a product of
distinct primes requires at least five such primes. -/
theorem five_prime_factors_of_nonsquare_composite_eleven_seed {E : Finset ℕ} {t : ℕ}
    (hPrime : ∀ p ∈ E, p.Prime) (hProduct : (∏ p ∈ E, p) = seedAt t)
    (ht : t ∈ compositeElevenHalfIndicesAtTwenty) (htNonSquare : t ∉ squareHalfIndices) :
    5 ≤ E.card := by
  obtain ⟨F,_,hLo,hHi,_⟩ := composite_eleven_short_block_factor_subset hPrime hProduct ht
  rw [if_neg htNonSquare] at hLo
  omega

#print axioms composite_eleven_short_block_rank_subset
#print axioms composite_eleven_short_block_factor_subset
#print axioms five_prime_factors_of_nonsquare_composite_eleven_seed

end OMA.Erdos1052Z11CompositeElevenShortBlockSupports
