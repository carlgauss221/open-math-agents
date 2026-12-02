import Erdos1052Z11NineSophiePairBudget
import Erdos1052Z11FarBinarySuccessorProductsWithoutLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourBinaryJointPairCofactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineSophiePairBudget (core45_nine_free_small_product_cap)
open OMA.Erdos1052Z11FarBinarySuccessorProductsWithoutLarge (core45_binary_successor_cofactor_without_large)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data from Erdos1052Z11Core45FarSieveData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 1000

/-- Ordinary cofactor supports of distinct binary successors share the free and small product budget. -/
theorem core45_nine_two_binary_joint_cofactors {n b p q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    T.card ≤ 20 → G.card = 9 → p ∈ B → q ∈ B → p ≠ q →
      (∀ x ∈ G, ¬ x ∣ p + 1) → (∀ x ∈ G, ¬ x ∣ q + 1) →
        ∃ j k D F : ℕ,
          j ≤ padicValNat 11 (p + 1) ∧ k ≤ padicValNat 11 (q + 1) ∧ D * F ≤ 10 ^ 508 ∧
          p + 1 = 2 * 11 ^ j * D ∧ q + 1 = 2 * 11 ^ k * F := by
  intro P T G m X B hCount hNine hp hq hpq hNoP hNoQ
  let S := T.filter (fun x => x ≤ 10 ^ 45)
  obtain ⟨j, hj, U, hU, hpSucc⟩ :=
    core45_binary_successor_cofactor_without_large h hS hm4 he4 hb hCore hp hNoP
  obtain ⟨k, hk, V, hV, hqSucc⟩ :=
    core45_binary_successor_cofactor_without_large h hS hm4 he4 hb hCore hq hNoQ
  change U ⊆ free b ∪ S at hU
  change V ⊆ free b ∪ S at hV
  obtain ⟨hPrimes, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hUnique := (facts hPrimes (supported_eleven (e := n.factorization 11)) hBalance).2.2.1
  have hFreeS : free b ∪ S ⊆ P := Finset.union_subset ((free_data b hb).1.trans hCoreP)
    ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hBP : B ⊆ P := (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hDisjoint : Disjoint U V := Finset.disjoint_left.mpr fun x hxU hxV => by
    have hxP := hFreeS (hU hxU)
    obtain ⟨hxPrime, hxTwo⟩ := hPrimes x hxP
    have hxEleven := (Finset.mem_filter.mp hxP).2
    have hxPSucc : x ∣ p + 1 := hpSucc.symm ▸ (Finset.dvd_prod_of_mem id hxU).mul_left _
    have hxQSucc : x ∣ q + 1 := hqSucc.symm ▸ (Finset.dvd_prod_of_mem id hxV).mul_left _
    exact hpq (hUnique x hxPrime hxTwo hxEleven p (hBP hp) q (hBP hq) hxPSucc hxQSucc)
  have hBudget : (∏ x ∈ U, x) * ∏ x ∈ V, x ≤ 10 ^ 508 := by
    rw [← Finset.prod_union hDisjoint]
    exact core45_nine_free_small_product_cap h hS hm4 he4 hb hCore hCount hNine
      (U ∪ V) (Finset.union_subset hU hV)
  exact ⟨j, k, ∏ x ∈ U, x, ∏ x ∈ V, x, hj, hk, hBudget, hpSucc, hqSucc⟩

private theorem binary_pair_product_le_of_joint_cofactors {p q j k D F a b : ℕ}
    (hj : j ≤ a) (hk : k ≤ b) (hBudget : D * F ≤ 10 ^ 508)
    (hp : p + 1 = 2 * 11 ^ j * D) (hq : q + 1 = 2 * 11 ^ k * F) :
    p * q ≤ 4 * 11 ^ (a + b) * 10 ^ 508 := by
  have hPow : (11 : ℕ) ^ (j + k) ≤ 11 ^ (a + b) :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add hj hk)
  calc
    _ ≤ (p + 1) * (q + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    _ = 4 * (11 ^ (j + k) * (D * F)) := by
      rw [hp, hq, pow_add]
      ring
    _ ≤ 4 * (11 ^ (a + b) * 10 ^ 508) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hPow hBudget)
    _ = _ := (Nat.mul_assoc _ _ _).symm

/-- Two binary successors of eleven weight at most three force one small prime. -/
theorem core45_nine_two_small_eleven_weights_one_small_prime {n b p q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    T.card ≤ 20 → G.card = 9 → p ∈ B → q ∈ B → p ≠ q →
      (∀ x ∈ G, ¬ x ∣ p + 1) → (∀ x ∈ G, ¬ x ∣ q + 1) →
      padicValNat 11 (p + 1) ≤ 3 → padicValNat 11 (q + 1) ≤ 3 →
        p < 10 ^ 258 ∨ q < 10 ^ 258 := by
  intro P T G m X B hCount hNine hp hq hpq hNoP hNoQ hpVal hqVal
  obtain ⟨j, k, D, F, hj, hk, hBudget, hpSucc, hqSucc⟩ :=
    core45_nine_two_binary_joint_cofactors h hS hm4 he4 hb hCore hCount hNine hp hq hpq hNoP hNoQ
  have hUpper : p * q ≤ 4 * 11 ^ 6 * 10 ^ 508 := by
    have hSum : (3 : ℕ) + 3 = 6 := rfl
    simpa only [hSum] using binary_pair_product_le_of_joint_cofactors
      (p := p) (q := q) (j := j) (k := k) (D := D) (F := F) (a := 3) (b := 3)
      (hj.trans hpVal) (hk.trans hqVal) hBudget hpSucc hqSucc
  by_contra! hBoth
  have hLower : (10 : ℕ) ^ 258 * 10 ^ 258 ≤ p * q := Nat.mul_le_mul hBoth.1 hBoth.2
  have hGap : 4 * 11 ^ 6 * 10 ^ 508 < (10 : ℕ) ^ 258 * 10 ^ 258 := by decide +kernel
  exact (not_le_of_gt hGap) (hLower.trans hUpper)

/-- The successor weights three and 259 give a joint bound on the two binary primes. -/
theorem core45_nine_low_weights_pair_product {n b p q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    T.card ≤ 20 → G.card = 9 → p ∈ B → q ∈ B → p ≠ q →
      (∀ x ∈ G, ¬ x ∣ p + 1) → (∀ x ∈ G, ¬ x ∣ q + 1) →
      padicValNat 11 (p + 1) ≤ 3 → padicValNat 11 (q + 1) ≤ 259 →
        p * q ≤ 4 * 11 ^ 262 * 10 ^ 508 := by
  intro P T G m X B hCount hNine hp hq hpq hNoP hNoQ hpVal hqVal
  obtain ⟨j, k, D, F, hj, hk, hBudget, hpSucc, hqSucc⟩ :=
    core45_nine_two_binary_joint_cofactors h hS hm4 he4 hb hCore hCount hNine hp hq hpq hNoP hNoQ
  have hSum : (3 : ℕ) + 259 = 262 := rfl
  simpa only [hSum] using binary_pair_product_le_of_joint_cofactors
    (p := p) (q := q) (j := j) (k := k) (D := D) (F := F) (a := 3) (b := 259)
    (hj.trans hpVal) (hk.trans hqVal) hBudget hpSucc hqSucc

#print axioms core45_nine_two_binary_joint_cofactors
#print axioms core45_nine_two_small_eleven_weights_one_small_prime
#print axioms core45_nine_low_weights_pair_product

end OMA.Erdos1052Z11NineFourBinaryJointPairCofactors
