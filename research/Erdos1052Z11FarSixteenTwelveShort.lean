import Erdos1052Z11FarSixteenElevenShort
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11LargeTailAbundanceGap

namespace OMA.Erdos1052Z11FarSixteenTwelveShort

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11FarExcludeShortElevenAtSixteen (core45_far_eleven_ge_838_at_sixteen)
open OMA.Erdos1052Z11FarSixteenElevenShort (core45_far_eleven_prefix_at_sixteen)
open OMA.Erdos1052Z11FarElevenWeightBudget (eleven_prefix_weight_le_295)
open OMA.Erdos1052Z11Core45ReducedDenominator (core45_prefix_reduced_den_le)
open OMA.Erdos1052Z11LargeTailAbundanceGap (no_abundance_balance_of_large_tail_at_seven_reduced)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 13000
set_option exponentiation.threshold 6000

/-- The reduced denominator after eleven exterior primes bounds a twelfth
prime and the two valuation sums for the resulting twelve-prime set. -/
theorem core45_far_twelve_short_at_sixteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → ∃ U ⊆ T, U.card = 12 ∧ (∀ p ∈ U, p < 10 ^ 502) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 2672 ∧
      (∑ p ∈ U, padicValNat 11 (p + 1)) ≤ 777 ∧ (∏ p ∈ U, p) ≤ 10 ^ 806 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let L : ℕ := 10 ^ 502
  change T.card ≤ 16 → _
  intro hCount
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨U, hU, hUCard, hUSmall, hUWeight2, hUProd, _⟩ :=
    core45_far_eleven_prefix_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  change U ⊆ T at hU
  let D := C ∪ U
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hAfter : P \ D = T \ U := by
    ext p
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hTail : (P \ D).card ≤ 5 := by
    rw [hAfter, Finset.card_sdiff_of_subset hU, hUCard]
    omega
  have hDisjoint : Disjoint C U := Finset.disjoint_left.mpr fun p hpC hpU =>
    (Finset.mem_sdiff.mp (hU hpU)).2 hpC
  have hPos (p : ℕ) (hp : p ∈ P) : 0 < p := (hP p hp).1.pos
  have hUPos (p : ℕ) (hp : p ∈ U) : 0 < p :=
    hPos p (Finset.mem_sdiff.mp (hU hp)).1
  have hDen := core45_prefix_reduced_den_le hb hDisjoint hUPos hUProd
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have heLo : 838 ≤ e := core45_far_eleven_ge_838_at_sixteen h hS hm4 he4 hb hCore hAbsent hCount
  have hmPow : L ≤ 2 ^ m :=
    (by decide +kernel : L ≤ 2 ^ 5006).trans (Nat.pow_le_pow_right Nat.zero_lt_two hmLo)
  have hePow : L ≤ 11 ^ e :=
    (by decide +kernel : L ≤ 11 ^ 838).trans (Nat.pow_le_pow_right (by decide) heLo)
  have hSmall : ∃ p ∈ P \ D, p < L := by
    by_contra! hFloor
    exact no_abundance_balance_of_large_tail_at_seven_reduced hPos hDP hDen
      (hTail.trans (by decide)) hFloor hmPow hePow (by decide +kernel) (abundance_eq_of_balance hP E)
  obtain ⟨p, hpD, hpSmall⟩ := hSmall
  obtain ⟨hpT, hpU⟩ := Finset.mem_sdiff.mp (hAfter ▸ hpD)
  have hpWeight2 : padicValNat 2 (p + 1) ≤ 1668 :=
    binary_weight_le_of_bound hpSmall (by decide +kernel)
  have hpWeight11 : padicValNat 11 (p + 1) ≤ 482 := by
    by_contra! hHi
    have hDvd : (11 : ℕ) ^ 483 ∣ p + 1 :=
      (padicValNat_dvd_iff_le_of_ne_one (by decide) (Nat.succ_ne_zero p)).mpr hHi
    exact (by decide +kernel : L < (11 : ℕ) ^ 483).not_ge
      ((Nat.le_of_dvd (Nat.succ_pos p) hDvd).trans (Nat.succ_le_of_lt hpSmall))
  have hUWeight11 := eleven_prefix_weight_le_295 hUCard hUPos hUProd
  refine ⟨insert p U, Finset.insert_subset hpT hU, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hpU, hUCard]
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hpSmall
    · exact (hUSmall q hq).trans_le (by decide +kernel)
  · rw [Finset.sum_insert hpU]
    omega
  · rw [Finset.sum_insert hpU]
    omega
  · rw [Finset.prod_insert hpU]
    calc
      _ ≤ L * 10 ^ 304 := Nat.mul_le_mul hpSmall.le hUProd
      _ = 10 ^ 806 := by dsimp only [L]; rw [← pow_add]

#print axioms core45_far_twelve_short_at_sixteen

end OMA.Erdos1052Z11FarSixteenTwelveShort
