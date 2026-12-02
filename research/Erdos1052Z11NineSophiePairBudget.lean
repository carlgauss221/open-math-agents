import Erdos1052Z11NineTwoNonseedLowBinaryFactorCut
import Erdos1052Z11FarBinarySuccessorProductsWithoutLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophiePairBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SophieSourceBudget (core45_free_product_le)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11FarBinarySuccessorProductsWithoutLarge (core45_binary_successor_cofactor_without_large)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data from Erdos1052Z11Core45FarSieveData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 5000

/-- The free core and small exteriors bound every ordinary successor support. -/
theorem core45_nine_free_small_product_cap {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 →
      ∀ D : Finset ℕ, D ⊆ free b ∪ S → (∏ x ∈ D, x) ≤ 10 ^ 508 := by
  intro P T S G hCount hNine D hD
  obtain ⟨hPrimes, _, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hFreeCore := (free_data b hb).1
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hFreeS : free b ∪ S ⊆ P := Finset.union_subset (hFreeCore.trans hCoreP) hSP
  have hDisjoint : Disjoint (free b) S := Finset.disjoint_left.mpr fun p hpF hpS =>
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hpS)).2 (hFreeCore hpF)
  have hSmall := (core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).2.2.2.1
  change (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 271) at hSmall
  rw [hNine] at hSmall
  calc
    _ ≤ ∏ p ∈ free b ∪ S, p :=
      Finset.prod_le_prod_of_subset_of_one_le' hD (fun p hp _ => (hPrimes p (hFreeS hp)).1.pos)
    _ = (∏ p ∈ free b, p) * ∏ p ∈ S, p := Finset.prod_union hDisjoint
    _ ≤ 10 ^ 192 * 10 ^ 316 := Nat.mul_le_mul (core45_free_product_le b hb) hSmall
    _ = _ := (pow_add (10 : ℕ) 192 316).symm

/-- Two different binary sources with small eleven weights have a joint size bound. -/
theorem core45_nine_two_low_binary_factor_product {n b p q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    T.card ≤ 20 → G.card = 9 → p ∈ B → q ∈ B → p ≠ q →
      (∀ x ∈ G, ¬ x ∣ p + 1) → (∀ x ∈ G, ¬ x ∣ q + 1) →
      padicValNat 11 (p + 1) ≤ 3 → padicValNat 11 (q + 1) ≤ 498 →
      p * q ≤ 4 * 11 ^ 501 * 10 ^ 508 := by
  intro P T G X B hCount hNine hp hq hne hNoP hNoQ hpVal hqVal
  let S := T.filter (fun x => x ≤ 10 ^ 45)
  obtain ⟨j, hj, D, hD, hpSucc⟩ :=
    core45_binary_successor_cofactor_without_large h hS hm4 he4 hb hCore hp hNoP
  obtain ⟨k, hk, F, hF, hqSucc⟩ :=
    core45_binary_successor_cofactor_without_large h hS hm4 he4 hb hCore hq hNoQ
  change D ⊆ free b ∪ S at hD
  change F ⊆ free b ∪ S at hF
  obtain ⟨hPrimes, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hUnique := (facts hPrimes (supported_eleven (e := n.factorization 11)) hBalance).2.2.1
  have hFreeS : free b ∪ S ⊆ P := Finset.union_subset ((free_data b hb).1.trans hCoreP)
    ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hBP : B ⊆ P := (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hDisjoint : Disjoint D F := Finset.disjoint_left.mpr fun x hxD hxF => by
    have hxP := hFreeS (hD hxD)
    obtain ⟨hxPrime, hxTwo⟩ := hPrimes x hxP
    have hxEleven := (Finset.mem_filter.mp hxP).2
    have hxPSucc : x ∣ p + 1 := hpSucc.symm ▸ (Finset.dvd_prod_of_mem id hxD).mul_left _
    have hxQSucc : x ∣ q + 1 := hqSucc.symm ▸ (Finset.dvd_prod_of_mem id hxF).mul_left _
    exact hne (hUnique x hxPrime hxTwo hxEleven p (hBP hp) q (hBP hq) hxPSucc hxQSucc)
  have hBudget : (∏ x ∈ D, x) * ∏ x ∈ F, x ≤ 10 ^ 508 := by
    rw [← Finset.prod_union hDisjoint]
    exact core45_nine_free_small_product_cap h hS hm4 he4 hb hCore hCount hNine
      (D ∪ F) (Finset.union_subset hD hF)
  have hPow : (11 : ℕ) ^ (j + k) ≤ 11 ^ 501 :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add (hj.trans hpVal) (hk.trans hqVal))
  calc
    _ ≤ (p + 1) * (q + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    _ = 4 * (11 ^ (j + k) * ((∏ x ∈ D, x) * ∏ x ∈ F, x)) := by
      rw [hpSucc, hqSucc, pow_add]
      ring
    _ ≤ 4 * (11 ^ 501 * 10 ^ 508) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hPow hBudget)
    _ = _ := (Nat.mul_assoc _ _ _).symm

#print axioms core45_nine_free_small_product_cap
#print axioms core45_nine_two_low_binary_factor_product

end OMA.Erdos1052Z11NineSophiePairBudget
