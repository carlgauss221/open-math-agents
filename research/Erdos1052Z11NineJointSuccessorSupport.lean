import Erdos1052Z11ExactOddSuccessorSupport
import Erdos1052Z11NineSophiePairBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineJointSuccessorSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSuccessorOddSupport (prime_dvd_successor_iff_dvd_odd_part)
open OMA.Erdos1052Z11ExactOddSuccessorSupport (core45_exact_odd_successor_support)
open OMA.Erdos1052Z11NineSophiePairBudget (core45_nine_free_small_product_cap)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data from Erdos1052Z11Core45FarSieveData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 5000

/-- A finite set of large exterior suppliers shares one cofactor budget.
Each successor keeps its large prime divisors as separate factors. -/
theorem core45_nine_joint_successor_support {n b : ℕ} {I : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 20 → G.card = 9 → I ⊆ G →
      ∃ (j : ℕ → ℕ) (D : ℕ → Finset ℕ),
        (∀ p ∈ I, D p ⊆ free b ∪ S ∧ (∀ q ∈ D p, q ∣ p + 1) ∧
          p + 1 = 2 ^ (padicValNat 2 (p + 1)) * 11 ^ (j p) * (∏ q ∈ D p, q) *
            (∏ q ∈ G.filter (fun x => x ∣ p + 1), q)) ∧
        (∏ p ∈ I, ∏ q ∈ D p, q) ≤ 10 ^ 508 := by
  intro P T G S hCount hNine hI
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, _, _, _, _, _⟩ :=
    facts hP (supported_eleven (e := n.factorization 11)) hBalance
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hGP : G ⊆ P := hGT.trans Finset.sdiff_subset
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hFreeCore := (free_data b hb).1
  have hFreeSmall : free b ∪ S ⊆ P := Finset.union_subset (hFreeCore.trans hCoreP) hSP
  have hFreeDisjoint : Disjoint (free b) S := Finset.disjoint_left.mpr fun p hpFree hpS =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpS).1).2 (hFreeCore hpFree)
  have hShape {v : ℕ} (hvT : v ∈ T) :
      ∃ (j : ℕ) (C : Finset ℕ), C ⊆ free b ∪ S ∧ (∀ p ∈ C, p ∣ v + 1) ∧
        v + 1 = 2 ^ (padicValNat 2 (v + 1)) * 11 ^ j * (∏ p ∈ C, p) *
          ∏ p ∈ G.filter (fun p => p ∣ v + 1), p := by
    let w := padicValNat 2 (v + 1)
    let V := (v + 1) / 2 ^ w
    let U := S.filter (fun p => p ∣ V)
    let H := G.filter (fun p => p ∣ v + 1)
    let W := T.filter (fun p => p ∣ V)
    have hV : v + 1 = 2 ^ w * V :=
      (Nat.mul_div_cancel' (pow_padicValNat_dvd : (2 : ℕ) ^ w ∣ v + 1)).symm
    have hVDvd : V ∣ v + 1 := hV.symm ▸ dvd_mul_left V (2 ^ w)
    obtain ⟨j, C, hC, hExact⟩ := core45_exact_odd_successor_support h hS hm4 he4 hb hCore hvT hV
    change V = 11 ^ j * (∏ p ∈ C, p) * ∏ p ∈ W, p at hExact
    have hW : W = U ∪ H := by
      apply Finset.Subset.antisymm
      · intro p hpW
        obtain ⟨hpT, hpV⟩ := Finset.mem_filter.mp hpW
        by_cases hpSmall : p ≤ (10 : ℕ) ^ 45
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpSmall⟩, hpV⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, lt_of_not_ge hpSmall⟩, hpV.trans hVDvd⟩)
      · intro p hp
        rcases Finset.mem_union.mp hp with hpU | hpH
        · obtain ⟨hpS, hpV⟩ := Finset.mem_filter.mp hpU
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hpS, hpV⟩
        · obtain ⟨hpG, hpSucc⟩ := Finset.mem_filter.mp hpH
          obtain ⟨hpPrime, hpTwo⟩ := hP p (hGP hpG)
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hpG,
            (prime_dvd_successor_iff_dvd_odd_part hpPrime hpTwo hV).mp hpSucc⟩
    have hUH : Disjoint U H := Finset.disjoint_left.mpr fun p hpU hpH =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hpH : p ∈ G)).2.not_ge
        (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hpU : p ∈ S)).2
    have hUS : U ⊆ S := Finset.filter_subset _ _
    have hCU : Disjoint C U := hFreeDisjoint.mono hC hUS
    refine ⟨j, C ∪ U, Finset.union_subset_union hC hUS, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hpC | hpU
      · apply Nat.dvd_trans _ hVDvd
        rw [hExact]
        exact ((Finset.dvd_prod_of_mem id hpC).mul_left _).mul_right _
      · exact (Finset.mem_filter.mp hpU).2.trans hVDvd
    · calc
        v + 1 = 2 ^ w * V := hV
        _ = 2 ^ w * 11 ^ j * (∏ p ∈ C ∪ U, p) * ∏ p ∈ H, p := by
          rw [hExact, hW, Finset.prod_union hUH, Finset.prod_union hCU]
          ac_rfl
  have hAll (p : ℕ) : ∃ (j : ℕ) (C : Finset ℕ), p ∈ I →
      C ⊆ free b ∪ S ∧ (∀ q ∈ C, q ∣ p + 1) ∧
        p + 1 = 2 ^ (padicValNat 2 (p + 1)) * 11 ^ j * (∏ q ∈ C, q) *
          (∏ q ∈ G.filter (fun x => x ∣ p + 1), q) := by
    by_cases hp : p ∈ I
    · obtain ⟨j, C, hShapeP⟩ := hShape (hGT (hI hp))
      exact ⟨j, C, fun _ => hShapeP⟩
    · exact ⟨0, ∅, fun hpI => (hp hpI).elim⟩
  choose j D hEach using hAll
  have hDisjoint : (I : Set ℕ).PairwiseDisjoint D := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr fun r hrp hrq => ?_
    have hrP := hFreeSmall ((hEach p hp).1 hrp)
    obtain ⟨hrPrime, hrTwo⟩ := hP r hrP
    exact hpq (hUnique r hrPrime hrTwo (Finset.mem_filter.mp hrP).2
      p (hGP (hI hp)) q (hGP (hI hq)) ((hEach p hp).2.1 r hrp) ((hEach q hq).2.1 r hrq))
  have hUnion : I.biUnion D ⊆ free b ∪ S := by
    intro q hq
    obtain ⟨p, hpI, hqp⟩ := Finset.mem_biUnion.mp hq
    exact (hEach p hpI).1 hqp
  refine ⟨j, D, hEach, ?_⟩
  calc
    (∏ p ∈ I, ∏ q ∈ D p, q) = ∏ q ∈ I.biUnion D, q := (Finset.prod_biUnion hDisjoint).symm
    _ ≤ 10 ^ 508 := core45_nine_free_small_product_cap h hS hm4 he4 hb hCore hCount hNine
      (I.biUnion D) hUnion

#print axioms core45_nine_joint_successor_support

end OMA.Erdos1052Z11NineJointSuccessorSupport
