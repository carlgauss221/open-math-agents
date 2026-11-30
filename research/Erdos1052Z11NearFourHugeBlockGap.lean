import Erdos1052Z11NearFourSeedTail
import Erdos1052Z11Core45ReducedDenominator
import Erdos1052Z11LargeTailAbundanceGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourHugeBlockGap

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourSeedTail (NearFourSeedTail)
open OMA.Erdos1052Z11Core45ReducedDenominator (core45_prefix_reduced_den_le_of_product)
open OMA.Erdos1052Z11LargeTailAbundanceGap (no_abundance_balance_of_large_tail_at_seven_reduced)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 16000
set_option maxHeartbeats 6600000
set_option exponentiation.threshold 1800

/-- Four large seed blocks force a tail whose abundance contribution is too
small to close the gap from the prefix. -/
theorem core45_near_no_four_huge_blocks {n b r : ℕ} {U : Finset ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he1000 : 1000 ≤ n.factorization 11)
    (hTail : let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      let T := P \ coreWith2179742219647188991 b
      NearFourSeedTail T U (padicValNat 2 n) (n.factorization 11) r A B)
    (hALarge : ∀ a ∈ A, 10 ^ 872 < a) (hBLarge : ∀ a ∈ B, 10 ^ 872 < a) : False := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let V := C ∪ U
  let L : ℕ := 10 ^ 535
  let N := ∏ p ∈ U, p
  change NearFourSeedTail T U m e r A B at hTail
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hUP : U ⊆ P := hTail.prefix_subset.trans Finset.sdiff_subset
  have hVP : V ⊆ P := Finset.union_subset hCP hUP
  have hUPos (p : ℕ) (hp : p ∈ U) : 0 < p := (hP p (hUP hp)).1.pos
  have hNPos : 0 < N := Finset.prod_pos hUPos
  have hDisjoint : Disjoint C U := Finset.disjoint_left.mpr fun p hpC hpU =>
    (Finset.mem_sdiff.mp (hTail.prefix_subset hpU)).2 hpC
  have hDen : (∏ p ∈ V, W p).den ≤ 10 ^ 531 := calc
    _ ≤ (10 : ℕ) ^ 194 * 10 ^ 337 :=
      core45_prefix_reduced_den_le_of_product hb hDisjoint hUPos hTail.prefix_prod
    _ = 10 ^ 531 := (pow_add 10 194 337).symm
  have hAfter : P \ V = T \ U := by
    ext p
    simp only [V, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hCard : (P \ V).card ≤ 7 := by
    rw [hAfter, hTail.tail_card]
    decide

  have hmLo : 5006 ≤ m := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hBinaryFloor : L + 1 < (2 : ℕ) ^ 1800 := by decide +kernel
  have hrPow : (2 : ℕ) ^ (m - 1466) ≤ r + 1 :=
    Nat.le_of_dvd (Nat.succ_pos r) (two_pow_dvd_of_binary_weight hTail.nonseed_weight)
  have hrLarge : L < r := Nat.lt_of_succ_lt_succ
    (hBinaryFloor.trans_le ((Nat.pow_le_pow_right Nat.zero_lt_two (by omega)).trans hrPow))
  have hProductFloor : L * N ≤ 10 ^ 872 := calc
    _ ≤ (10 : ℕ) ^ 535 * 10 ^ 337 := Nat.mul_le_mul_left L hTail.prefix_prod
    _ = 10 ^ 872 := (pow_add 10 535 337).symm
  have hLarge (p : ℕ) (hp : p ∈ P \ V) : L ≤ p := by
    by_cases hpr : p = r
    · exact hpr.symm ▸ hrLarge.le
    have hpTail : p ∈ T \ U := hAfter ▸ hp
    obtain ⟨hpT, hpU⟩ := Finset.mem_sdiff.mp hpTail
    have hpOut : p ∈ T.erase r \ U :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hpr, hpT⟩, hpU⟩
    have hpPrime := (hP p (Finset.mem_sdiff.mp hp).1).1
    have hpDiv : p ∣ (A ++ B).prod := by
      rw [List.prod_append]
      exact hTail.seed_primes_dvd p hpOut
    obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hpPrime)).mp hpDiv
    obtain ⟨q, _, _, haSupport, hUnique⟩ := hTail.block_support a ha
    have haDiv : a ∣ p * N := (hUnique p hpOut hpa).symm ▸ haSupport
    have haLarge : 10 ^ 872 < a := (List.mem_append.mp ha).elim (hALarge a) (hBLarge a)
    have haUpper : a ≤ p * N := Nat.le_of_dvd (Nat.mul_pos hpPrime.pos hNPos) haDiv
    exact (Nat.lt_of_mul_lt_mul_right ((hProductFloor.trans_lt haLarge).trans_le haUpper)).le

  have hmBig : L ≤ 2 ^ m := ((Nat.lt_succ_self L).trans hBinaryFloor).le.trans
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have heBig : L ≤ 11 ^ e := (by decide +kernel : L ≤ (11 : ℕ) ^ 1000).trans
    (Nat.pow_le_pow_right (by decide) he1000)
  exact no_abundance_balance_of_large_tail_at_seven_reduced
    (fun p hp => (hP p hp).1.pos) hVP hDen hCard hLarge hmBig heBig (by decide +kernel)
    (abundance_eq_of_balance hP E)

end OMA.Erdos1052Z11NearFourHugeBlockGap
