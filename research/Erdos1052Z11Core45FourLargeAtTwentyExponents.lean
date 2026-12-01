import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45FourLargeAtTwentyExponents

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_small_product)
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix_of_scale)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 100000

private theorem mixed_denominator_bound_le_seed_powers :
    (10 : ℕ) ^ 29376 ≤ 2 ^ 97585 ∧ (10 : ℕ) ^ 29376 ≤ 11 ^ 28209 := by
  decide +kernel

/-- Four large exterior primes leave six denominators after folding the
core and small primes. Bounding these denominators bounds both exponents. -/
theorem core45_four_large_at_twenty_exponents {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 4 →
      m ≤ 97582 ∧ e ≤ 28206 ∧ m / 2 ∈ nearEighteenBinaryHalfIndices := by
  intro P T G m e hCount hG
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let R := ∏ p ∈ C ∪ S, W p
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSCard : S.card ≤ 16 := by omega
  have hProd : (∏ p ∈ S, p) ≤ (10 : ℕ) ^ 720 := calc
    _ ≤ ∏ _p ∈ S, (10 : ℕ) ^ 45 :=
      Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
    _ = ((10 : ℕ) ^ 45) ^ S.card := by simp
    _ ≤ ((10 : ℕ) ^ 45) ^ 16 := Nat.pow_le_pow_right (by decide) hSCard
    _ = _ := (pow_mul 10 45 16).symm
  obtain ⟨hDCard, hPos, hR, hDen, hBalance⟩ :=
    core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hProd
  change D.card = G.card + 2 at hDCard
  change ∀ p ∈ D, 0 < p at hPos
  change 0 ≤ R at hR
  change R.den ≤ 10 ^ 194 * 10 ^ 720 at hDen
  change R * (∏ p ∈ D, W p) = 2 at hBalance
  have hCard : D.card = 6 := by omega
  have hDenBound : R.den ≤ 10 ^ 914 := hDen.trans_eq (pow_add 10 194 720).symm
  have hScale : 1022 * R.den < (10 : ℕ) ^ 918 :=
    (Nat.mul_le_mul_left 1022 hDenBound).trans_lt (by decide +kernel)
  obtain ⟨U, hUD, hUCard, hUShort, _⟩ :=
    exists_mixed_denominator_prefix_of_scale (k := 6) (show D.card ≤ 9 by omega)
      hCard.ge hPos hR hScale hBalance
  have hU : U = D := Finset.eq_of_subset_of_card_le hUD (hCard.trans_le hUCard.ge)
  have hCut (p : ℕ) (hp : p ∈ D) : p < (10 : ℕ) ^ 29376 := by
    simpa only [← pow_mul, show 918 * 2 ^ (6 - 1) = 29376 by decide] using
      hUShort p (hU.symm ▸ hp)
  have hmMem : (2 : ℕ) ^ m ∈ D := Finset.mem_insert_self _ _
  have heMem : (11 : ℕ) ^ e ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hmHi : m < 97585 := by
    by_contra! hTooLarge
    exact (hCut _ hmMem).not_ge (mixed_denominator_bound_le_seed_powers.1.trans
      (Nat.pow_le_pow_right Nat.zero_lt_two hTooLarge))
  have heHi : e < 28209 := by
    by_contra! hTooLarge
    exact (hCut _ heMem).not_ge (mixed_denominator_bound_le_seed_powers.2.trans
      (Nat.pow_le_pow_right (by decide) hTooLarge))
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmBound : m ≤ 97582 := by omega
  have heBound : e ≤ 28206 := by omega
  have hmCatalog := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore
    (hmBound.trans (by decide))).1
  exact ⟨hmBound, heBound, hmCatalog⟩

#print axioms core45_four_large_at_twenty_exponents

end OMA.Erdos1052Z11Core45FourLargeAtTwentyExponents
