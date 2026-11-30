import Erdos1052Z11FarSixteenNoElevenSquare
import Erdos1052Z11FarFourHugeExteriors
import Erdos1052Z11ReducedPrefixTailIteration
import Erdos1052Z11Core45ReducedDenominator
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSixteenExplicitBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open OMA.Erdos1052Z11FarSixteenRelativeSeedBound (core45_far_sixteen_relative_seed_bound)
open OMA.Erdos1052Z11FarFourHugeExteriors (core45_far_four_huge_exteriors)
open OMA.Erdos1052Z11Core45ReducedDenominator (core45_prefix_reduced_den_le_of_product)
open OMA.Erdos1052Z11ReducedPrefixTailIteration (no_abundance_balance_with_marked_tail)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open private nine_short_primes_product_le from Erdos1052Z11FarSixteenHalfIndexCounts
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 13000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 16000

/-- Both far cores with at most sixteen exterior primes have a bounded
binary valuation. Four large primes leave at most three short extensions
of the known nine-prime prefix. -/
theorem core45_far_sixteen_binary_lt_106764 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → padicValNat 2 n < 106764 := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  change T.card ≤ 16 → m < 106764
  intro hCount
  by_contra! hmBig
  obtain ⟨U, hU, hUCard, hUSmall⟩ := far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent
  change U ⊆ T at hU
  obtain ⟨H, hH, hHCard, hHuge⟩ :=
    core45_far_four_huge_exteriors h hS hm4 he4 hb hCore hAbsent hmBig hCount hU hUCard hUSmall
  change H ⊆ T \ U at hH
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  let D := C ∪ U
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hAfter : P \ D = T \ U := by
    ext p
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hTail : (T \ U).card ≤ 7 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 9
  have hOther : ((T \ U) \ H).card ≤ 3 := by
    rw [Finset.card_sdiff_of_subset hH, hHCard]
    exact Nat.sub_le_sub_right hTail 4
  have hDisjoint : Disjoint C U := Finset.disjoint_left.mpr fun p hpC hpU =>
    (Finset.mem_sdiff.mp (hU hpU)).2 hpC
  have hDen : (∏ p ∈ D, W p).den ≤ 10 ^ (462 - 4) := by
    have hUProd := nine_short_primes_product_le hUCard hUSmall
    have hProd := core45_prefix_reduced_den_le_of_product hb hDisjoint
      (fun p hp => (hP p (Finset.mem_sdiff.mp (hU hp)).1).1.pos) hUProd
    change (∏ p ∈ D, W p).den ≤ 10 ^ 194 * 10 ^ 264 at hProd
    rw [← pow_add] at hProd
    exact hProd
  have hmFloor : 10 ^ (462 * 2 ^ 3) ≤ 2 ^ m := calc
    _ ≤ ((2 : ℕ) ^ 4) ^ 3696 := Nat.pow_le_pow_left (by decide : 10 ≤ (2 : ℕ) ^ 4) _
    _ = 2 ^ (4 * 3696) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have heRel : m ≤ 7 * e + 1400 := (core45_far_sixteen_relative_seed_bound h hS hm4 he4 hb hCore hAbsent hCount).2
  have heFloor : 10 ^ (462 * 2 ^ 3) ≤ 11 ^ e := calc
    _ ≤ (11 : ℕ) ^ 3696 := Nat.pow_le_pow_left (by decide : 10 ≤ (11 : ℕ)) _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  exact no_abundance_balance_with_marked_tail (a := 462) (k := 3) (fun p hp => (hP p hp).1.pos)
    hDP (hAfter.symm ▸ hH) (hAfter.symm ▸ hTail) (hAfter.symm ▸ hOther)
    (by decide) hDen hHuge hmFloor heFloor (abundance_eq_of_balance hP E)

end OMA.Erdos1052Z11FarSixteenExplicitBound
