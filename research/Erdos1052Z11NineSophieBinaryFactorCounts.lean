import Erdos1052Z11NineSophieLowElevenFactor
import Erdos1052Z11NearNormalizedSophieBlocks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieBinaryFactorCounts

open scoped BigOperators
open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (raw_sophie_block_scale)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 10000

/-- A bound below one fifth of the leading binary scale is below either normalized block. -/
theorem sophie_element_below_block {u K : ℕ} (hu : 2 ≤ u) (hOdd : Odd u) (sign : Bool)
    (hBound : 5 * K < (2 : ℕ) ^ (u - 1)) :
    K < (if sign then plusBlock u else minusBlock u) := by
  let R := if sign then sophiePlus u else sophieMinus u
  let Q := if sign then plusBlock u else minusBlock u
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
  exact Nat.lt_of_mul_lt_mul_left (hBound.trans_le (hFloor.trans h5))

/-- The two normalized blocks partition the binary support into disjoint prime sets. -/
theorem normalized_sophie_prime_factor_partition {u : ℕ} {B : Finset ℕ}
    (hOdd : Odd u) (hu : 2503 ≤ u)
    (hPrimes : ∀ p ∈ B, p.Prime) (hProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5) :
    Disjoint (plusBlock u).primeFactors (minusBlock u).primeFactors ∧
      (plusBlock u).primeFactors.card + (minusBlock u).primeFactors.card = B.card := by
  obtain ⟨hBlocks, hPlusPos, hMinusPos⟩ := normalized_sophie_blocks_large_product hOdd hu
  have hUnion : (plusBlock u).primeFactors ∪ (minusBlock u).primeFactors = B := by
    rw [← Nat.primeFactors_mul (Nat.zero_lt_of_lt hPlusPos).ne' (Nat.zero_lt_of_lt hMinusPos).ne',
      hBlocks, ← hProduct, Nat.primeFactors_prod hPrimes]
  have hSquare : Squarefree (∏ p ∈ B, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hPrimes p hp).squarefree
    intro p hp q hq hpq
    apply Nat.coprime_iff_isRelPrime.mp
    exact (hPrimes p hp).coprime_iff_not_dvd.mpr fun hd =>
      hpq ((Nat.prime_dvd_prime_iff_eq (hPrimes p hp) (hPrimes q hq)).mp hd)
  have hDisjoint : Disjoint (plusBlock u).primeFactors (minusBlock u).primeFactors := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    have hD := mul_dvd_mul (Nat.mem_primeFactors.mp hp).2.1 (Nat.mem_primeFactors.mp hq).2.1
    rw [hBlocks, ← hProduct] at hD
    exact (Nat.squarefree_iff_prime_squarefree.mp hSquare p (Nat.mem_primeFactors.mp hp).1) hD
  exact ⟨hDisjoint, by rw [← Finset.card_union_of_disjoint hDisjoint, hUnion]⟩

/-- A squarefree block with a smaller prime factor has at least two factors. -/
theorem prime_factor_card_ge_two {Q p : ℕ}
    (hp : p ∈ Q.primeFactors) (hProduct : (∏ x ∈ Q.primeFactors, x) = Q) (hLt : p < Q) :
    2 ≤ Q.primeFactors.card := by
  classical
  by_contra! hCard
  have hSub : ({p} : Finset ℕ) ⊆ Q.primeFactors := Finset.singleton_subset_iff.mpr hp
  have hLe : Q.primeFactors.card ≤ ({p} : Finset ℕ).card := by
    rw [Finset.card_singleton]
    omega
  have hEq := (Finset.eq_of_subset_of_card_le hSub hLe).symm
  rw [hEq, Finset.prod_singleton] at hProduct
  exact hLt.ne hProduct

#print axioms sophie_element_below_block
#print axioms normalized_sophie_prime_factor_partition
#print axioms prime_factor_card_ge_two

end OMA.Erdos1052Z11NineSophieBinaryFactorCounts
