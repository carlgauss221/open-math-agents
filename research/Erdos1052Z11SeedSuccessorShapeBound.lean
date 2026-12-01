import Erdos1052Z11Core45FarSieveData
import Erdos1052Z11SupportedSieveAfterCore38
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11WeightedExteriorAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeedSuccessorShapeBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 14000
set_option maxHeartbeats 6500000

/-- The available core primes and the listed exterior divisors bound the
part of a seed prime's successor away from two and eleven. -/
theorem core45_seed_successor_shape_bound {n b y : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    y ∈ T → (y ∣ 2 ^ m + 1 ∨ y ∣ 1 + 11 ^ e) → U ⊆ T → y ∉ U →
      (∀ p ∈ T, p ∣ y + 1 → p ∈ U) →
      ∃ j : ℕ, 11 ^ j ∣ y + 1 ∧ y + 1 ≤ 2 * 11 ^ j * (10 ^ 194 * ∏ p ∈ U, p) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  change y ∈ T → (y ∣ 2 ^ m + 1 ∨ y ∣ 1 + 11 ^ e) → U ⊆ T → y ∉ U →
    (∀ p ∈ T, p ∣ y + 1 → p ∈ U) →
    ∃ j : ℕ, 11 ^ j ∣ y + 1 ∧ y + 1 ≤ 2 * 11 ^ j * (10 ^ 194 * ∏ p ∈ U, p)
  intro hy hySeed hU hyNotU hExterior
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hyP, hyNotC⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨hyPrime, hyTwo⟩ := hP y hyP
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hyWeight : padicValNat 2 (y + 1) = 1 := by
    rcases hySeed with hyB | hyE
    · exact binary_weight_of_even_seed hyPrime hyTwo (show m % 2 = 0 by omega) hyB
    · exact binary_weight_of_even_seed hyPrime hyTwo (show e % 2 = 0 by omega)
        (by simpa only [Nat.add_comm] using hyE)
  let A := C ∪ U
  let F := free b ∪ U
  obtain ⟨hFree, _, hFreeCover⟩ := free_data b hb
  have hAP : A ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hFA : F ⊆ A := Finset.union_subset_union hFree (Finset.Subset.refl _)
  have hF11 : 11 ∉ F := fun h11 =>
    (Finset.mem_filter.mp (hAP (hFA h11))).2 (Finset.mem_singleton_self 11)
  have hCover (p : ℕ) (hp : p ∈ A) :
      p = 5 ∨ p = 61 ∨ p ∈ F ∨ ∃ q ∈ A, p ∣ q + 1 := by
    rcases Finset.mem_union.mp hp with hpC | hpU
    · rcases hFreeCover p hpC with h5 | h61 | hpFree | ⟨q, hq, hDvd⟩
      · exact Or.inl h5
      · exact Or.inr (Or.inl h61)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hpFree)))
      · exact Or.inr (Or.inr (Or.inr ⟨q, Finset.mem_union_left _ hq, hDvd⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hpU)))
  have hyOut : y ∉ A := fun hyA => (Finset.mem_union.mp hyA).elim hyNotC hyNotU
  have hClosure := (facts hP (supported_eleven (e := e)) E).1
  have hFactors (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11)
      (hDiv : p ∣ y + 1) : p ∈ A := by
    have hpP := hClosure p hp hp2 (by simpa using hp11) y hyP hDiv
    by_cases hpC : p ∈ C
    · exact Finset.mem_union_left _ hpC
    · exact Finset.mem_union_right _ (hExterior p (Finset.mem_sdiff.mpr ⟨hpP, hpC⟩) hDiv)
  obtain ⟨a, j, ha, D, hDF, hShape⟩ :=
    successor_shape_for_core hP E hm4 he4 hAP hFA hF11 hCover hyP hyOut hFactors
  have haDiv : (2 : ℕ) ^ a ∣ y + 1 := by
    rw [hShape]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have haLe : a ≤ padicValNat 2 (y + 1) := by
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero y)).mp haDiv
  have haEq : a = 1 := by omega
  rw [haEq, pow_one] at hShape
  have hElevenDvd : (11 : ℕ) ^ j ∣ y + 1 := by
    rw [hShape]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hFPos : 0 < ∏ p ∈ F, p := Finset.prod_pos fun p hp => (hP p (hAP (hFA hp))).1.pos
  have hDProd : (∏ p ∈ D, p) ≤ ∏ p ∈ F, p :=
    Nat.le_of_dvd hFPos (Finset.prod_dvd_prod_of_subset D F id hDF)
  have hDisjoint : Disjoint (free b) U := Finset.disjoint_left.mpr fun p hp hpU =>
    (Finset.mem_sdiff.mp (hU hpU)).2 (hFree hp)
  have hFreeCap : (∏ p ∈ free b, p) ≤ 10 ^ 194 :=
    (by decide +kernel : ∀ b ∈ partners, (∏ p ∈ free b, p) ≤ 10 ^ 194) b hb
  have hFProd : (∏ p ∈ F, p) ≤ 10 ^ 194 * ∏ p ∈ U, p := by
    dsimp only [F]
    rw [Finset.prod_union hDisjoint]
    exact Nat.mul_le_mul_right _ hFreeCap
  exact ⟨j, hElevenDvd, hShape.le.trans (Nat.mul_le_mul_left _ (hDProd.trans hFProd))⟩

#print axioms core45_seed_successor_shape_bound

end OMA.Erdos1052Z11SeedSuccessorShapeBound
