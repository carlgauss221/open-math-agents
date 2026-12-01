import Erdos1052Z11Core45FarSieveData
import Erdos1052Z11WeightedExteriorAfterCore45
import Erdos1052Z11ExteriorSuccessorOddSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExactOddSuccessorSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSuccessorOddSupport (prime_dvd_successor_iff_dvd_odd_part)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

/-- The odd part of an exterior successor contains a power of eleven, free
core factors, and exactly one copy of each exterior prime dividing it. -/
theorem core45_exact_odd_successor_support {n b r q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let D := T.filter (fun p => p ∣ q)
    r ∈ T → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q →
      ∃ (j : ℕ) (F : Finset ℕ), F ⊆ free b ∧ q = 11 ^ j * (∏ p ∈ F, p) * ∏ p ∈ D, p := by
  intro P T D hr hPow
  let C := coreWith2179742219647188991 b
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hrP, hrC⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hrPrime, hrTwo⟩ := hP r hrP
  have hDP : D ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hrNotD : r ∉ D := by
    intro hrD
    have hrDvd := (prime_dvd_successor_iff_dvd_odd_part hrPrime hrTwo hPow).2
      (Finset.mem_filter.mp hrD).2
    exact hrPrime.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_refl r)).2 hrDvd))
  have hrOut : r ∉ C ∪ D := fun hrIn => (Finset.mem_union.mp hrIn).elim hrC hrNotD
  have hCP' : C ∪ D ⊆ P := Finset.union_subset hCP hDP
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  have hFree' : free b ∪ D ⊆ C ∪ D := Finset.union_subset_union hFree (Finset.Subset.rfl)
  have hNoEleven' : 11 ∉ free b ∪ D := by
    intro h11
    rcases Finset.mem_union.mp h11 with hFree11 | hD11
    · exact hNoEleven hFree11
    · exact (Finset.mem_filter.mp (hDP hD11)).2 (Finset.mem_singleton_self 11)
  have hCover' (p : ℕ) (hp : p ∈ C ∪ D) :
      p = 5 ∨ p = 61 ∨ p ∈ free b ∪ D ∨ ∃ t ∈ C ∪ D, p ∣ t + 1 := by
    rcases Finset.mem_union.mp hp with hpC | hpD
    · rcases hCover p hpC with h5 | h61 | hpFree | ⟨t, htC, htDvd⟩
      · exact Or.inl h5
      · exact Or.inr (Or.inl h61)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hpFree)))
      · exact Or.inr (Or.inr (Or.inr ⟨t, Finset.mem_union_left _ htC, htDvd⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hpD)))
  have hFactors (p : ℕ) (hp : p.Prime) (hpTwo : p ≠ 2) (hpEleven : p ≠ 11)
      (hpDvd : p ∣ r + 1) : p ∈ C ∪ D := by
    have hpP := (facts hP (supported_eleven (e := n.factorization 11)) E).1
      p hp hpTwo (by simpa only [Finset.mem_singleton] using hpEleven) r hrP hpDvd
    by_cases hpC : p ∈ C
    · exact Finset.mem_union_left _ hpC
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hpP, hpC⟩,
          (prime_dvd_successor_iff_dvd_odd_part hp hpTwo hPow).1 hpDvd⟩)
  obtain ⟨a, j, _, F, hF, hShape⟩ :=
    successor_shape_for_core hP E hm4 he4 hCP' hFree' hNoEleven' hCover' hrP hrOut hFactors
  let A := ∏ p ∈ F, p
  have hPrime (p : ℕ) (hp : p ∈ F) : p.Prime ∧ p ≠ 2 := hP p (hCP' (hFree' (hF hp)))
  have hAPos : 0 < A := Finset.prod_pos fun p hp => (hPrime p hp).1.pos
  have hOddA : ¬ (2 : ℕ) ∣ A := by
    apply Nat.prime_two.prime.not_dvd_finsetProd
    intro p hp hpDvd
    exact (hPrime p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hPrime p hp).1).mp hpDvd).symm
  have hOddEleven : ¬ (2 : ℕ) ∣ 11 ^ j := fun hDvd =>
    (by decide : ¬ (2 : ℕ) ∣ 11) (Nat.prime_two.dvd_of_dvd_pow hDvd)
  have hOdd : ¬ (2 : ℕ) ∣ 11 ^ j * A := fun hDvd =>
    (Nat.prime_two.dvd_mul.mp hDvd).elim hOddEleven hOddA
  have hElevenPos : 0 < (11 : ℕ) ^ j := Nat.pow_pos (by decide)
  have hTwoPos : 0 < (2 : ℕ) ^ a := Nat.pow_pos (by decide)
  have hShape' : r + 1 = 2 ^ a * (11 ^ j * A) := by simpa only [A, Nat.mul_assoc] using hShape
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha : padicValNat 2 (r + 1) = a := by
    rw [hShape', padicValNat.mul hTwoPos.ne' (Nat.mul_pos hElevenPos hAPos).ne',
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hOdd, add_zero]
  have hqShape : q = 11 ^ j * A := Nat.eq_of_mul_eq_mul_left hTwoPos (by
    rw [ha] at hPow
    exact hPow.symm.trans hShape')
  have hDF : D ⊆ F := by
    intro p hpD
    obtain ⟨hpT, hpq⟩ := Finset.mem_filter.mp hpD
    have hpP := (Finset.mem_sdiff.mp hpT).1
    have hpPrime := (hP p hpP).1
    have hpEleven : p ≠ 11 := fun heq =>
      (Finset.mem_filter.mp hpP).2 (Finset.mem_singleton.mpr heq)
    rw [hqShape] at hpq
    have hpA : p ∣ ∏ t ∈ F, t := (hpPrime.dvd_mul.mp hpq).resolve_left fun hpPow =>
      hpEleven ((Nat.prime_dvd_prime_iff_eq hpPrime (by decide : Nat.Prime 11)).mp
        (hpPrime.dvd_of_dvd_pow hpPow))
    obtain ⟨t, ht, hpDvd⟩ := (hpPrime.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp hpA
    have hEq := (Nat.prime_dvd_prime_iff_eq hpPrime (hPrime t ht).1).mp hpDvd
    exact hEq.symm ▸ ht
  let FCore := F ∩ free b
  have hDisjoint : Disjoint FCore D := by
    refine Finset.disjoint_left.mpr fun p hpF hpD => ?_
    have hpC := hFree (Finset.mem_inter.mp hpF).2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpD).1).2 hpC
  have hPartition : F = FCore ∪ D := by
    apply Finset.Subset.antisymm
    · intro p hp
      rcases Finset.mem_union.mp (hF hp) with hpFree | hpD
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp, hpFree⟩)
      · exact Finset.mem_union_right _ hpD
    · exact Finset.union_subset Finset.inter_subset_left hDF
  refine ⟨j, FCore, Finset.inter_subset_right, ?_⟩
  calc
    q = 11 ^ j * (∏ p ∈ F, p) := hqShape
    _ = 11 ^ j * (∏ p ∈ FCore, p) * ∏ p ∈ D, p := by
      rw [hPartition, Finset.prod_union hDisjoint, Nat.mul_assoc]

#print axioms core45_exact_odd_successor_support

end OMA.Erdos1052Z11ExactOddSuccessorSupport
