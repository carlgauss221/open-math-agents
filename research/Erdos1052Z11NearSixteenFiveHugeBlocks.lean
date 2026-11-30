import Erdos1052Z11NearFiveSeedTail
import Erdos1052Z11Core45ReducedDenominator
import Erdos1052Z11LargeTailAbundanceGap

namespace OMA.Erdos1052Z11NearSixteenFiveHugeBlocks

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFiveSeedTail (core45_near_five_seed_tail)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45ReducedDenominator (core45_prefix_reduced_den_le_of_product)
open OMA.Erdos1052Z11LargeTailAbundanceGap (no_abundance_balance_of_large_tail_at_seven_reduced)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private lower_of_two_pow_dvd two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 5000

/-- Five large seed blocks force six tail primes whose weights are too
small to close the reduced abundance gap of the ten-prime prefix. -/
theorem core45_near_sixteen_no_five_huge_blocks {n b c : ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hBProd : B.prod = (1 + 11 ^ n.factorization 11) / 122)
    (hALarge : ∀ a ∈ A, 10 ^ 746 < a) (hBLarge : ∀ a ∈ B, 10 ^ 746 < a)
    (hBPos : 0 < B.length) (hLen : A.length + B.length = 5) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → False := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let L : ℕ := 10 ^ 480
  change T.card ≤ 16 → False
  intro hCount
  have hLarge266 : (10 : ℕ) ^ 266 ≤ 10 ^ 746 := by decide +kernel
  obtain ⟨U, r, hTail⟩ := core45_near_five_seed_tail h hS hm4 he4 hb hCore hc hcD he382
    hAProd hBProd (fun a ha => hLarge266.trans_lt (hALarge a ha))
    (fun a ha => hLarge266.trans_lt (hBLarge a ha)) hLen hCount
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hU : U ⊆ T := hTail.prefix_subset
  have hUPos (p : ℕ) (hp : p ∈ U) : 0 < p := (hP p (Finset.mem_sdiff.mp (hU hp)).1).1.pos
  have hUProdPos : 0 < ∏ p ∈ U, p := Finset.prod_pos hUPos
  have hmLo : 5006 ≤ m := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hrBig : L < r := lower_of_two_pow_dvd
    (by decide +kernel : L + 1 < (2 : ℕ) ^ 2000)
    (two_pow_dvd_of_binary_weight ((by omega : 2000 ≤ m - 1227).trans hTail.nonseed_weight))
  have hSeedBig (p : ℕ) (hp : p ∈ T.erase r \ U) : L < p := by
    have hpPrime :=
      (hP p (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp).1)).1).1
    have hpDvd : p ∣ (A ++ B).prod := by
      simpa only [List.prod_append] using hTail.seed_primes_dvd p hp
    obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hpPrime)).mp hpDvd
    obtain ⟨q, _, _, hDvd, hUnique⟩ := hTail.block_support a ha
    rw [← hUnique p hp hpa] at hDvd
    have hLower : L * 10 ^ 266 < a := by
      dsimp only [L]
      rw [← pow_add]
      exact (List.mem_append.mp ha).elim (hALarge a) (hBLarge a)
    exact Nat.lt_of_mul_lt_mul_right (hLower.trans_le
      ((Nat.le_of_dvd (Nat.mul_pos hpPrime.pos hUProdPos) hDvd).trans
        (Nat.mul_le_mul_left p hTail.prefix_prod)))
  let D := C ∪ U
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hAfter : P \ D = T \ U := by
    ext p
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hBig (p : ℕ) (hp : p ∈ P \ D) : L ≤ p := by
    rw [hAfter] at hp
    by_cases heq : p = r
    · exact heq ▸ hrBig.le
    obtain ⟨hpT, hpU⟩ := Finset.mem_sdiff.mp hp
    exact (hSeedBig p (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨heq, hpT⟩, hpU⟩)).le
  have hDisjoint : Disjoint C U := Finset.disjoint_left.mpr fun p hpC hpU =>
    (Finset.mem_sdiff.mp (hU hpU)).2 hpC
  have hDen : (∏ p ∈ D, W p).den ≤ 10 ^ 460 := calc
    _ ≤ 10 ^ 194 * 10 ^ 266 :=
      core45_prefix_reduced_den_le_of_product hb hDisjoint hUPos hTail.prefix_prod
    _ = 10 ^ 460 := by rw [← pow_add]
  have hCard : (P \ D).card ≤ 7 := by
    rw [hAfter, hTail.tail_card]
    decide
  have hmBig : L ≤ 2 ^ m := (by decide +kernel : L ≤ (2 : ℕ) ^ 2000).trans
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have heBig : L ≤ 11 ^ e := by
    obtain ⟨a, ha⟩ := List.length_pos_iff_exists_mem.mp hBPos
    have hBProdPos : 0 < B.prod := List.prod_pos fun x hx => Nat.zero_lt_of_lt (hBLarge x hx)
    have hBLe : B.prod ≤ 1 + 11 ^ e := by
      rw [hBProd]
      exact Nat.div_le_self _ _
    have hSmall : L < 1 + 11 ^ e :=
      ((by decide +kernel : L ≤ 10 ^ 746).trans_lt (hBLarge a ha)).trans_le
        ((Nat.le_of_dvd hBProdPos (List.dvd_prod ha)).trans hBLe)
    rw [Nat.add_comm] at hSmall
    exact Nat.le_of_lt_succ hSmall
  exact no_abundance_balance_of_large_tail_at_seven_reduced (fun p hp => (hP p hp).1.pos) hDP hDen
    hCard hBig hmBig heBig (by decide +kernel) (abundance_eq_of_balance hP hBalance)

#print axioms core45_near_sixteen_no_five_huge_blocks

end OMA.Erdos1052Z11NearSixteenFiveHugeBlocks
