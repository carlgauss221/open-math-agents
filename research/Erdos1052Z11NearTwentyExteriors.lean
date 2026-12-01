import Erdos1052Z11Core45ExteriorParity
import Erdos1052Z11NearTwoSeedCountCasesAtEighteen
import Erdos1052Z11NearNoBinarySupplierForNonseeds
import Erdos1052Z11NearBinaryJointCofactors
import Erdos1052Z11NearBinaryBlockCofactorObstruction
import Erdos1052Z11NearNormalizedSophieBlocks

namespace OMA.Erdos1052Z11NearTwentyExteriors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ExteriorParity (core45_even_exterior_card)
open OMA.Erdos1052Z11NearEighteenSeedPartition (core45_near_seed_partition_at_eighteen)
open OMA.Erdos1052Z11NearTwoSeedCountCasesAtEighteen (core45_near_two_seed_count_cases_at_eighteen)
open OMA.Erdos1052Z11NearNoBinarySupplierForNonseeds (core45_near_no_binary_supplier_for_nonseeds)
open OMA.Erdos1052Z11NearBinaryJointCofactors (core45_near_binary_joint_cofactors)
open OMA.Erdos1052Z11NearBinarySuccessorResidues (near_binary_successor_residues_of_mem)
open OMA.Erdos1052Z11NearBinaryBlockCofactorObstruction
  (binary_block_no_singleton binary_block_no_pair_of_small_cofactors)
open OMA.Erdos1052Z11NearEighteenExponentWindow (core45_near_eighteen_exponent_window)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock sophie_normalized_block_eq)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 3000

private theorem four_binary_factors_contradict_successor_cofactors
    {B : Finset ℕ} {s : ℕ} {a : ℕ → ℕ}
    (hIndex : s ∈ nearEighteenBinaryHalfIndices)
    (hCard : B.card = 4) (hPrime : ∀ p ∈ B, p.Prime)
    (hProd : (∏ p ∈ B, p) = sophieNormalizedBlock s true * sophieNormalizedBlock s false)
    (hShape : ∀ p ∈ B, 0 < a p ∧ p + 1 = 2 * 11 ^ padicValNat 11 (p + 1) * a p)
    (hCap : (∏ p ∈ B, a p) ≤ 10 ^ 512) : False := by
  let C (sign : Bool) := sophieNormalizedBlock s sign
  let J (sign : Bool) := B.filter (fun p => p ∣ C sign)
  change (∏ p ∈ B, p) = C true * C false at hProd
  have hSplit : C true * C false ∣ ∏ p ∈ B, p := by rw [hProd]
  have hDiv (sign : Bool) : C sign ∣ ∏ p ∈ B, p := by
    cases sign
    · exact (dvd_mul_left (C false) (C true)).trans hSplit
    · exact (dvd_mul_right (C true) (C false)).trans hSplit
  have hBlockProd (sign : Bool) : (∏ p ∈ J sign, p) = C sign :=
    prime_divisor_filter_product_eq hPrime (hDiv sign)
  have hCoprime := coprime_of_mul_dvd_prime_product hPrime hSplit
  have hDisjoint : Disjoint (J true) (J false) := Finset.disjoint_left.mpr fun p hp hp' => by
    have hBoth := Nat.dvd_gcd (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hp').2
    rw [hCoprime.gcd_eq_one] at hBoth
    exact (hPrime p (Finset.mem_filter.mp hp).1).not_dvd_one hBoth
  have hPart : B = J true ∪ J false := by
    refine Finset.Subset.antisymm ?_ (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    intro p hp
    have hDvd : p ∣ C true * C false := hProd ▸ Finset.dvd_prod_of_mem id hp
    rcases (hPrime p hp).dvd_mul.mp hDvd with hPos | hNeg
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hPos⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hNeg⟩)
  have hCards : (J true).card + (J false).card = 4 := by
    rw [← Finset.card_union_of_disjoint hDisjoint, ← hPart]
    exact hCard
  have hEach (sign : Bool) : 2 ≤ (J sign).card := by
    have hProps := near_binary_successor_residues_of_mem hIndex sign
    have hLarge : (2 : ℕ) ^ 2500 ≤ C sign := hProps.2.2.2
    by_contra! hFew
    by_cases hZero : (J sign).card = 0
    · have hEmpty := Finset.card_eq_zero.mp hZero
      have hBlock := hBlockProd sign
      rw [hEmpty, Finset.prod_empty] at hBlock
      exact (show ¬ (2 : ℕ) ^ 2500 ≤ 1 by decide +kernel) (hBlock.symm ▸ hLarge)
    obtain ⟨p, hSingle⟩ := Finset.card_eq_one.mp (by omega : (J sign).card = 1)
    have hpJ : p ∈ J sign := hSingle.symm ▸ Finset.mem_singleton_self p
    have hp : p ∈ B := Finset.mem_of_mem_filter _ hpJ
    have ha : a p ≤ 10 ^ 512 :=
      (Finset.single_le_prod' (fun q hq => (hShape q hq).1) hp).trans hCap
    have hBlock : p = C sign := by
      simpa only [hSingle, Finset.prod_singleton] using hBlockProd sign
    exact binary_block_no_singleton (hBlock.symm ▸ hLarge) (hBlock.symm ▸ hProps.1)
      ha (hShape p hp).2
  have hReject (sign : Bool) (hSmall : (∏ p ∈ J sign, a p) ≤ 10 ^ 256) : False := by
    have hCard : (J sign).card = 2 := by
      cases sign <;> have := hEach true <;> have := hEach false <;> omega
    obtain ⟨p, q, hpq, hPair⟩ := Finset.card_eq_two.mp hCard
    have hp : p ∈ B := Finset.mem_of_mem_filter _ (hPair.symm ▸ Finset.mem_insert_self _ _)
    have hq : q ∈ B := Finset.mem_of_mem_filter _
      (hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have hProd := hBlockProd sign
    rw [hPair, Finset.prod_pair hpq] at hProd hSmall
    obtain ⟨_, hResidue, hClear, hLo⟩ := near_binary_successor_residues_of_mem hIndex sign
    exact binary_block_no_pair_of_small_cofactors hLo hResidue hClear
      (hPrime p hp).pos (hPrime q hq).pos (hShape p hp).1 (hShape q hq).1 hSmall
      hProd (hShape p hp).2 (hShape q hq).2
  by_cases hSmall : (∏ p ∈ J true, a p) ≤ 10 ^ 256
  · exact hReject true hSmall
  apply hReject false
  by_contra! hLarge
  have hStrict : (10 : ℕ) ^ 256 * 10 ^ 256 < (∏ p ∈ J true, a p) * ∏ p ∈ J false, a p :=
    (Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hSmall) (by decide)).trans_le
      (Nat.mul_le_mul_left _ hLarge.le)
  rw [← pow_add, ← Finset.prod_union hDisjoint, ← hPart] at hStrict
  exact hStrict.not_ge hCap

/-- Each of the four close profiles requires at least twenty simple
primes outside its 45-prime core. -/
theorem core45_near_twenty_exteriors {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    20 ≤ T.card := by
  intro P T
  have hEven : T.card % 2 = 0 := core45_even_exterior_card h hS hm4 he4 hb hCore
  by_contra! hSmall
  have hCount : T.card ≤ 18 := by omega
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let s := m / 2
  let X := (2 ^ m + 1) / 5
  let B := G.filter (fun p => p ∣ X)
  have hCard : B.card = 4 :=
    (core45_near_two_seed_count_cases_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount).1
  have hNo := core45_near_no_binary_supplier_for_nonseeds h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨a, ha, hCap⟩ := core45_near_binary_joint_cofactors h hS hm4 he4 hb hCore hc hcD hCount hNo
  have hProd : (∏ p ∈ B, p) = X :=
    (core45_near_seed_partition_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount).2.2.2.1
  obtain ⟨hmLo, _, _, hIndex, _, _, _⟩ :=
    core45_near_eighteen_exponent_window h hS hm4 he4 hb hCore hc hcD hCount
  change 5006 ≤ m at hmLo
  change m % 4 = 2 at hm4
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hm : 2 * s = m := by dsimp only [s]; omega
  have hsResidue : s % 8 = 1 ∨ s % 8 = 3 :=
    core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have hSplit := (normalized_sophie_blocks_large_product hsOdd hsLo).1
  rw [hm] at hSplit
  have hCanonical : sophieNormalizedBlock s true * sophieNormalizedBlock s false = X := by
    simpa only [sophie_normalized_block_eq hsResidue, if_true, Bool.false_eq_true, if_false] using hSplit
  have hPrime (p : ℕ) (hp : p ∈ B) : p.Prime := by
    have hpG : p ∈ G := (Finset.mem_filter.mp hp).1
    have hpT : p ∈ T := (Finset.mem_filter.mp hpG).1
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hpT).1
    exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
  exact four_binary_factors_contradict_successor_cofactors hIndex hCard hPrime
    (hProd.trans hCanonical.symm) ha hCap

#print axioms core45_near_twenty_exteriors

end OMA.Erdos1052Z11NearTwentyExteriors
