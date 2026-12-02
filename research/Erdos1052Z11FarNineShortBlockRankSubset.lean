import Erdos1052Z11CompositeElevenShortBlockSupports
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNineShortBlockRankSubset

open scoped BigOperators
open OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty (seedAt squareHalfIndices)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty
  (compositeElevenHalfIndicesAtTwenty composite_eleven_half_indices_at_twenty_range)
open OMA.Erdos1052Z11CompositeElevenShortBlocks
  (compositeElevenShortBlockIndices seedAt_not_prime_of_mem_composite_short_indices)
open OMA.Erdos1052Z11CompositeElevenShortBlockSupports (shortBlockRankExponent)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open private short_factor_pair_data short_block_dvd nonprime_block_support_has_at_least_two
  from Erdos1052Z11CompositeElevenShortBlockSupports
open private seed_at_lower seed_at_le_pow seed_pair_index_sum_le
  from Erdos1052Z11CompositeElevenLargeSupportAtTwenty

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 6500

private theorem block_support_subset {T : Finset ℕ} {i t : ℕ}
    (hBlock : seedAt i ∣ seedAt t)
    (hAvoid : ∀ p ∈ T, p ≤ 10 ^ 45 → ¬ p ∣ seedAt i) :
    (T.filter (fun p => p ∣ seedAt i)) ⊆
      (T.filter (fun p => 10 ^ 45 < p)).filter (fun p => p ∣ seedAt t) := by
  intro p hp
  obtain ⟨hpT, hpBlock⟩ := Finset.mem_filter.mp hp
  have hpLarge : 10 ^ 45 < p := lt_of_not_ge fun hpSmall => hAvoid p hpT hpSmall hpBlock
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpLarge⟩, hpBlock.trans hBlock⟩

/-- If small exteriors avoid the short blocks, their prime supports supply a bounded
subset of the large normalized seed factors. -/
theorem short_block_rank_subset_if_small_avoided {T : Finset ℕ} {t : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hSeed : seedAt t ∣ ∏ p ∈ T, p)
    (ht : t ∈ compositeElevenHalfIndicesAtTwenty)
    (hAvoid : ∀ i ∈ compositeElevenShortBlockIndices, i ∣ t →
      ∀ p ∈ T, p ≤ 10 ^ 45 → ¬ p ∣ seedAt i) :
    ∃ F ⊆ (T.filter (fun p => 10 ^ 45 < p)).filter (fun p => p ∣ seedAt t),
      (if t ∈ squareHalfIndices then 2 else 4) ≤ F.card ∧
        (∏ p ∈ F, p) ≤ (11 : ℕ) ^ shortBlockRankExponent t := by
  obtain ⟨i, j, hiMem, hjMem, hiOdd, hjOdd, hiLo, hjLo, _, _, hEq, hCoprime,
    hSquare, hiSquare, hShort⟩ := short_factor_pair_data ht
  have htOdd : Odd t := hEq.symm ▸ hiOdd.mul hjOdd
  have hiDvd : i ∣ t := ⟨j, hEq⟩
  have hiBlock := short_block_dvd hiOdd htOdd hiDvd
  have hA := hiBlock.trans hSeed
  let A := T.filter fun p => p ∣ seedAt i
  have hASub := block_support_subset hiBlock (hAvoid i hiMem hiDvd)
  have hProdA : (∏ p ∈ A, p) = seedAt i := prime_divisor_filter_product_eq hPrime hA
  have hSeedLo {k : ℕ} (hk : 191 ≤ k) : 1 < seedAt k :=
    (Nat.one_le_pow 361 10 (by decide)).trans_lt (seed_at_lower hk)
  have hTwoA : 2 ≤ A.card := nonprime_block_support_has_at_least_two hPrime hA
    (hSeedLo hiLo) (seedAt_not_prime_of_mem_composite_short_indices hiMem)
  by_cases htSquare : t ∈ squareHalfIndices
  · have hExp : 2 * i ≤ shortBlockRankExponent t := by
      rw [shortBlockRankExponent, if_pos htSquare]
      exact Nat.mul_le_mul_left 2 (hiSquare htSquare)
    have hBound : (∏ p ∈ A, p) ≤ (11 : ℕ) ^ shortBlockRankExponent t :=
      hProdA.trans_le ((seed_at_le_pow i).trans (Nat.pow_le_pow_right (by decide) hExp))
    exact ⟨A, hASub, (if_pos htSquare).symm ▸ hTwoA, hBound⟩
  have hDistinct : i ≠ j := fun hij => htSquare (hSquare hij)
  have hjDvd : j ∣ t := ⟨i, hEq.trans (Nat.mul_comm i j)⟩
  have hjBlock := short_block_dvd hjOdd htOdd hjDvd
  have hB := hjBlock.trans hSeed
  let B := T.filter fun p => p ∣ seedAt j
  have hBSub := block_support_subset hjBlock (hAvoid j hjMem hjDvd)
  have hProdB : (∏ p ∈ B, p) = seedAt j := prime_divisor_filter_product_eq hPrime hB
  have hTwoB : 2 ≤ B.card := nonprime_block_support_has_at_least_two hPrime hB
    (hSeedLo hjLo) (seedAt_not_prime_of_mem_composite_short_indices hjMem)
  have hDisjoint : Disjoint A B := Finset.disjoint_left.mpr fun p hpA hpB => by
    have hpOne := Nat.dvd_gcd (Finset.mem_filter.mp hpA).2 (Finset.mem_filter.mp hpB).2
    rw [(hCoprime hDistinct).gcd_eq_one] at hpOne
    exact (hPrime p (Finset.mem_filter.mp hpA).1).ne_one (Nat.dvd_one.mp hpOne)
  have hFour : 4 ≤ (A ∪ B).card := by
    rw [Finset.card_union_of_disjoint hDisjoint]
    omega
  have htHi := (composite_eleven_half_indices_at_twenty_range t ht).2
  have hSum := seed_pair_index_sum_le hiLo hjLo (hEq ▸ htHi)
  have hExp : 2 * (i + j) ≤ shortBlockRankExponent t := by
    rw [shortBlockRankExponent, if_neg htSquare]
    by_cases htSmall : t ≤ 83000
    · rw [if_pos htSmall]
      exact Nat.mul_le_mul_left 2 (hShort htSmall)
    · rw [if_neg htSmall]
      exact Nat.mul_le_mul_left 2 hSum
  have hBound : (∏ p ∈ A ∪ B, p) ≤ (11 : ℕ) ^ shortBlockRankExponent t := calc
    _ = seedAt i * seedAt j := by rw [Finset.prod_union hDisjoint, hProdA, hProdB]
    _ ≤ (11 : ℕ) ^ (2 * i) * 11 ^ (2 * j) :=
      Nat.mul_le_mul (seed_at_le_pow i) (seed_at_le_pow j)
    _ = 11 ^ (2 * (i + j)) := by rw [Nat.mul_add, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hExp
  exact ⟨A ∪ B, Finset.union_subset hASub hBSub, (if_neg htSquare).symm ▸ hFour, hBound⟩

#print axioms short_block_rank_subset_if_small_avoided

end OMA.Erdos1052Z11FarNineShortBlockRankSubset
