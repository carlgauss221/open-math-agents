import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11SeedSuccessorShapeBound
import Erdos1052Z11Core45SeedSmallOrders
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarBinarySuccessorProductsWithoutLarge

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eleven_small_product)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

/-- A binary seed factor with no large successor divisor uses only free core
primes and small exteriors away from two and eleven. -/
theorem core45_binary_successor_cofactor_without_large {n b p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    p ∈ B → (∀ q ∈ G, ¬ q ∣ p + 1) →
      ∃ j : ℕ, j ≤ padicValNat 11 (p + 1) ∧
        ∃ D ⊆ free b ∪ S, p + 1 = 2 * 11 ^ j * ∏ x ∈ D, x := by
  intro P T G S m B hp hNone
  let e := n.factorization 11
  let C := coreWith2179742219647188991 b
  let A := C ∪ S
  let F := free b ∪ S
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hClosure := (facts hP (supported_eleven (e := e)) hBalance).1
  obtain ⟨hFree, _, hFreeCover⟩ := free_data b hb
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hSP : S ⊆ P := hST.trans Finset.sdiff_subset
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hAP : A ⊆ P := Finset.union_subset hCP hSP
  have hFA : F ⊆ A := Finset.union_subset_union hFree (Finset.Subset.refl _)
  have hF11 : 11 ∉ F := fun h11 =>
    (Finset.mem_filter.mp (hAP (hFA h11))).2 (Finset.mem_singleton_self 11)
  have hCover (p : ℕ) (hp : p ∈ A) :
      p = 5 ∨ p = 61 ∨ p ∈ F ∨ ∃ q ∈ A, p ∣ q + 1 := by
    rcases Finset.mem_union.mp hp with hpC | hpS
    · rcases hFreeCover p hpC with h5 | h61 | hpFree | ⟨q, hq, hDvd⟩
      · exact Or.inl h5
      · exact Or.inr (Or.inl h61)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hpFree)))
      · exact Or.inr (Or.inr (Or.inr ⟨q, Finset.mem_union_left _ hq, hDvd⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hpS)))
  have hRaw {p : ℕ} (hp : p ∈ B) : p ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hpG : p ∈ G := Finset.mem_of_mem_filter _ hp
  have hpP : p ∈ P := hGP hpG
  have hpOut : p ∉ A := fun hMem => (Finset.mem_union.mp hMem).elim
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hpG)).2
    (fun hSmall => (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp hSmall).2)
  have hFactors (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
      (hd : q ∣ p + 1) : q ∈ A := by
    have hqP := hClosure q hq hq2 (by simpa using hq11) p hpP hd
    by_cases hqC : q ∈ C
    · exact Finset.mem_union_left _ hqC
    have hqT : q ∈ T := Finset.mem_sdiff.mpr ⟨hqP, hqC⟩
    rcases le_or_gt q (10 ^ 45) with hSmall | hLarge
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqT, hSmall⟩)
    · exact (hNone q (Finset.mem_filter.mpr ⟨hqT, hLarge⟩) hd).elim
  obtain ⟨a, j, ha, D, hDF, hEq⟩ := successor_shape_for_core hP hBalance hm4 he4
    hAP hFA hF11 hCover hpP hpOut hFactors
  have hTwoDvd : (2 : ℕ) ^ a ∣ p + 1 := by
    rw [hEq]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hTwoVal : a ≤ padicValNat 2 (p + 1) := by
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp hTwoDvd
  have hpTwo : padicValNat 2 (p + 1) = 1 :=
    binary_weight_of_even_seed (hP p hpP).1 (hP p hpP).2 (by omega) (hRaw hp)
  rw [show a = 1 by omega, pow_one] at hEq
  have hElevenDvd : (11 : ℕ) ^ j ∣ p + 1 := by
    rw [hEq]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hPrimeEleven : (11 : ℕ).Prime := by decide
  have hj : j ≤ padicValNat 11 (p + 1) := by
    rw [← Nat.factorization_def _ hPrimeEleven]
    exact (hPrimeEleven.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp hElevenDvd
  exact ⟨j, hj, D, hDF, hEq⟩

theorem core45_far_binary_successor_cofactors_without_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    (∀ p ∈ B, ∀ q ∈ G, ¬ q ∣ p + 1) →
      ∀ p ∈ B, ∃ j : ℕ, j ≤ padicValNat 11 (p + 1) ∧
        ∃ D ⊆ free b ∪ S, p + 1 = 2 * 11 ^ j * ∏ x ∈ D, x := by
  intro P T G S m B hNone p hp
  exact core45_binary_successor_cofactor_without_large h hS hm4 he4 hb hCore hp (hNone p hp)

/-- Two successors use disjoint sets of supported prime factors away from two
and eleven, including the factors in the core. -/
theorem core45_far_binary_successor_products_without_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 18 → (∀ p ∈ B, ∀ q ∈ G, ¬ q ∣ p + 1) →
      (∀ p ∈ B, p + 1 ≤ 2 * 11 ^ (padicValNat 11 (p + 1)) * 10 ^ 478) ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → (p + 1) * (q + 1) ≤
        4 * 11 ^ (padicValNat 11 (p + 1) + padicValNat 11 (q + 1)) * 10 ^ 478) := by
  intro P T G m B hCount hNone
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let F := free b ∪ S
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, _⟩ := facts hP (supported_eleven (e := n.factorization 11)) hBalance
  obtain ⟨hFree, _, _⟩ := free_data b hb
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hSP : S ⊆ P := hST.trans Finset.sdiff_subset
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hFP : F ⊆ P := Finset.union_subset (hFree.trans hCP) hSP
  have hShape : ∀ p ∈ B, ∃ j : ℕ, j ≤ padicValNat 11 (p + 1) ∧
      ∃ D ⊆ F, p + 1 = 2 * 11 ^ j * ∏ x ∈ D, x :=
    core45_far_binary_successor_cofactors_without_large h hS hm4 he4 hb hCore hNone
  have hDisjoint : Disjoint (free b) S := Finset.disjoint_left.mpr fun p hpFree hpS =>
    (Finset.mem_sdiff.mp (hST hpS)).2 (hFree hpFree)
  have hFreeCap : (∏ p ∈ free b, p) ≤ 10 ^ 194 :=
    (by decide +kernel : ∀ b ∈ partners, (∏ p ∈ free b, p) ≤ 10 ^ 194) b hb
  have hSmallCap : (∏ p ∈ S, p) ≤ 10 ^ 284 :=
    core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount
  have hCap (D : Finset ℕ) (hDF : D ⊆ F) : (∏ p ∈ D, p) ≤ 10 ^ 478 := calc
    _ ≤ ∏ p ∈ F, p := Finset.prod_le_prod_of_subset_of_one_le' hDF
      fun p hp _ => (hP p (hFP hp)).1.pos
    _ = (∏ p ∈ free b, p) * ∏ p ∈ S, p := Finset.prod_union hDisjoint
    _ ≤ 10 ^ 194 * 10 ^ 284 := Nat.mul_le_mul hFreeCap hSmallCap
    _ = _ := (pow_add (10 : ℕ) 194 284).symm
  constructor
  · intro p hp
    obtain ⟨j, hj, D, hDF, hEq⟩ := hShape p hp
    calc
      _ = 2 * 11 ^ j * ∏ x ∈ D, x := hEq
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hj)) (hCap D hDF)
  · intro p hp q hq hpq
    obtain ⟨j, hj, D, hDF, hEqP⟩ := hShape p hp
    obtain ⟨k, hk, R, hRF, hEqQ⟩ := hShape q hq
    have hDR : Disjoint D R := Finset.disjoint_left.mpr fun r hrD hrR => by
      have hrP := hFP (hDF hrD)
      have hPDiv : r ∣ p + 1 := by
        rw [hEqP]
        exact (Finset.dvd_prod_of_mem (fun p => p) hrD).mul_left _
      have hQDiv : r ∣ q + 1 := by
        rw [hEqQ]
        exact (Finset.dvd_prod_of_mem (fun p => p) hrR).mul_left _
      exact hpq (hUnique r (hP r hrP).1 (hP r hrP).2 (Finset.mem_filter.mp hrP).2
        p (hGP (Finset.mem_of_mem_filter _ hp)) q (hGP (Finset.mem_of_mem_filter _ hq)) hPDiv hQDiv)
    calc
      _ = (2 * 2) * 11 ^ (j + k) * (∏ r ∈ D ∪ R, r) := by
        rw [hEqP, hEqQ, pow_add, Finset.prod_union hDR]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (Nat.add_le_add hj hk)))
        (hCap (D ∪ R) (Finset.union_subset hDF hRF))

#print axioms core45_binary_successor_cofactor_without_large
#print axioms core45_far_binary_successor_cofactors_without_large
#print axioms core45_far_binary_successor_products_without_large

end OMA.Erdos1052Z11FarBinarySuccessorProductsWithoutLarge
