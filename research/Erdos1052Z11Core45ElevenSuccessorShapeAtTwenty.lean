import Erdos1052Z11Core45FarSieveData
import Erdos1052Z11SupportedSieveAfterCore38
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052Z11FiveLargeSupportDistribution
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45ElevenSuccessorShapeAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

/-- A large eleven-seed prime with just one large divisor in its successor
has that divisor once, with remaining odd factors available in the core
or among the small exteriors. -/
theorem core45_eleven_successor_shape_of_unique_large_divisor {n b r y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    r ∈ G → y ∈ E → r ∣ y + 1 → (∀ q ∈ G, q ∣ y + 1 → q = r) →
      ∃ j : ℕ, ∃ D : Finset ℕ, D ⊆ free b ∪ S ∧
        y + 1 = 2 * 11 ^ j * r * ∏ q ∈ D, q := by
  intro P T S G e E hrG hyE hrDvd hOnly
  let C := coreWith2179742219647188991 b
  let U := insert r S
  let A := C ∪ U
  let F := free b ∪ U
  change e % 4 = 2 at he4
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hFree, _, hFreeCover⟩ := free_data b hb
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hUT : U ⊆ T := Finset.insert_subset (hGT hrG) hST
  have hAP : A ⊆ P := Finset.union_subset hCP (hUT.trans hTP)
  have hFA : F ⊆ A := Finset.union_subset_union hFree (Finset.Subset.refl U)
  have hF11 : 11 ∉ F := fun hp =>
    (Finset.mem_filter.mp (hAP (hFA hp))).2 (Finset.mem_singleton_self 11)
  obtain ⟨hyG, hyQuotient⟩ := Finset.mem_filter.mp hyE
  have hrP := hTP (hGT hrG)
  obtain ⟨hrPrime, hrTwo⟩ := hP r hrP
  have hyP := hTP (hGT hyG)
  obtain ⟨hyPrime, hyTwo⟩ := hP y hyP
  have hyBig : (10 : ℕ) ^ 45 < y := (Finset.mem_filter.mp hyG).2
  have hrBig : (10 : ℕ) ^ 45 < r := (Finset.mem_filter.mp hrG).2
  have hyRaw : y ∣ 1 + 11 ^ e :=
    (eleven_normalized_dvd_iff he4 hyPrime ((by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt hyBig))
      |>.mp hyQuotient
  have hyWeight : padicValNat 2 (y + 1) = 1 :=
    binary_weight_of_even_seed (a := 11) (j := e) hyPrime hyTwo (by omega)
      (by simpa only [Nat.add_comm] using hyRaw)
  have hyNe : y ≠ r := by
    have hTwice := two_mul_le hrPrime hrTwo hyPrime hyTwo hrDvd
    have hrLo := hrPrime.two_le
    omega
  have hyNotA : y ∉ A := by
    intro hp
    rcases Finset.mem_union.mp hp with hpC | hpU
    · exact (Finset.mem_sdiff.mp (hGT hyG)).2 hpC
    · rcases Finset.mem_insert.mp hpU with hpEq | hpS
      · exact hyNe hpEq
      · exact hyBig.not_ge (Finset.mem_filter.mp hpS).2
  have hCover (p : ℕ) (hp : p ∈ A) :
      p = 5 ∨ p = 61 ∨ p ∈ F ∨ ∃ q ∈ A, p ∣ q + 1 := by
    rcases Finset.mem_union.mp hp with hpC | hpU
    · rcases hFreeCover p hpC with h5 | h61 | hpFree | ⟨q, hq, hDvd⟩
      · exact Or.inl h5
      · exact Or.inr (Or.inl h61)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hpFree)))
      · exact Or.inr (Or.inr (Or.inr ⟨q, Finset.mem_union_left _ hq, hDvd⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hpU)))
  have hClosure := (facts hP (supported_eleven (e := e)) hBalance).1
  have hFactors (p : ℕ) (hpPrime : p.Prime) (hpTwo : p ≠ 2) (hpEleven : p ≠ 11)
      (hpDvd : p ∣ y + 1) : p ∈ A := by
    have hpP := hClosure p hpPrime hpTwo (by simpa only [Finset.mem_singleton] using hpEleven)
      y hyP hpDvd
    by_cases hpC : p ∈ C
    · exact Finset.mem_union_left _ hpC
    have hpT : p ∈ T := Finset.mem_sdiff.mpr ⟨hpP, hpC⟩
    by_cases hpSmall : p ≤ (10 : ℕ) ^ 45
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpT, hpSmall⟩))
    have hpG : p ∈ G := Finset.mem_filter.mpr ⟨hpT, lt_of_not_ge hpSmall⟩
    exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl (hOnly p hpG hpDvd)))
  obtain ⟨a, j, ha, H, hHF, hShape⟩ :=
    successor_shape_for_core hP hBalance hm4 he4 hAP hFA hF11 hCover hyP hyNotA hFactors
  have haDvd : (2 : ℕ) ^ a ∣ y + 1 := by
    rw [hShape]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have haLe : a ≤ padicValNat 2 (y + 1) := by
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero y)).mp haDvd
  have haOne : a = 1 := by omega
  rw [haOne, pow_one] at hShape
  have hrNoTwo : ¬ r ∣ 2 := fun hd =>
    hrTwo ((Nat.prime_dvd_prime_iff_eq hrPrime Nat.prime_two).mp hd)
  have hrNoEleven : ¬ r ∣ 11 := fun hd =>
    hrBig.not_ge ((Nat.le_of_dvd (by decide : 0 < (11 : ℕ)) hd).trans (by decide))
  have hrPow : ¬ r ∣ 2 * 11 ^ j := fun hd =>
    (hrPrime.dvd_mul.mp hd).elim hrNoTwo (fun he => hrNoEleven (hrPrime.dvd_of_dvd_pow he))
  have hrProd : r ∣ ∏ q ∈ H, q :=
    (hrPrime.dvd_mul.mp (hShape ▸ hrDvd)).resolve_left hrPow
  have hrH : r ∈ H := by
    obtain ⟨p, hp, hDvd⟩ := (Prime.dvd_finsetProd_iff hrPrime.prime _).mp hrProd
    have hpPrime := (hP p (hAP (hFA (hHF hp)))).1
    exact ((Nat.prime_dvd_prime_iff_eq hrPrime hpPrime).mp hDvd).symm ▸ hp
  let D := H.erase r
  have hD : D ⊆ free b ∪ S := by
    intro p hp
    rcases Finset.mem_union.mp (hHF (Finset.mem_of_mem_erase hp)) with hpFree | hpU
    · exact Finset.mem_union_left _ hpFree
    · exact Finset.mem_union_right _
        ((Finset.mem_insert.mp hpU).resolve_left (Finset.ne_of_mem_erase hp))
  refine ⟨j, D, hD, ?_⟩
  rw [hShape, ← Finset.mul_prod_erase H (fun q : ℕ => q) hrH, Nat.mul_assoc (2 * 11 ^ j) r]

#print axioms core45_eleven_successor_shape_of_unique_large_divisor

end OMA.Erdos1052Z11Core45ElevenSuccessorShapeAtTwenty
