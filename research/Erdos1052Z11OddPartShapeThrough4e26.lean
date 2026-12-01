import Erdos1052Z11FarSmallBinaryOneExteriorSupport
import Erdos1052Z11WeightedExteriorAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11OddPartShapeThrough4e26

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData

/-- The odd part of an exterior successor is a power of eleven times
a squarefree product of free core primes and other exterior primes. -/
theorem core45_exterior_successor_factorization {n b r q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    r ∈ T → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q →
      ∃ (j : ℕ) (F : Finset ℕ), 1 ≤ padicValNat 2 (r + 1) ∧ F ⊆ free b ∪ T.erase r ∧
        0 < (∏ p ∈ F, p) ∧ q = 11 ^ j * (∏ p ∈ F, p) := by
  intro P T hr hPow
  let C := coreWith2179742219647188991 b
  let U := T.erase r
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  have hUT : U ⊆ T := Finset.erase_subset _ _
  have hUP : U ⊆ P := fun d hd => (Finset.mem_sdiff.mp (hUT hd)).1
  have hAllP : C ∪ U ⊆ P := Finset.union_subset hCP hUP
  have hAllFree : free b ∪ U ⊆ C ∪ U :=
    Finset.union_subset_union hFree (Finset.Subset.refl U)
  have hAllNoEleven : 11 ∉ free b ∪ U := by
    intro hMem
    rcases Finset.mem_union.mp hMem with hFreeMem | hUMem
    · exact hNoEleven hFreeMem
    · exact (Finset.mem_filter.mp (hUP hUMem)).2 (Finset.mem_singleton_self 11)
  have hAllCover : ∀ d ∈ C ∪ U,
      d = 5 ∨ d = 61 ∨ d ∈ free b ∪ U ∨ ∃ f ∈ C ∪ U, d ∣ f + 1 := by
    intro d hd
    rcases Finset.mem_union.mp hd with hdC | hdU
    · rcases hCover d hdC with hFive | hSixtyOne | hdFree | ⟨f, hf, hDiv⟩
      · exact Or.inl hFive
      · exact Or.inr (Or.inl hSixtyOne)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hdFree)))
      · exact Or.inr (Or.inr (Or.inr ⟨f, Finset.mem_union_left _ hf, hDiv⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hdU)))
  have hrOutAll : r ∉ C ∪ U := by
    intro hMem
    exact (Finset.mem_union.mp hMem).elim hrOut (fun hrU => (Finset.mem_erase.mp hrU).1 rfl)
  have hFactors (d : ℕ) (hd : d.Prime) (hd2 : d ≠ 2) (hd11 : d ≠ 11)
      (hdSucc : d ∣ r + 1) : d ∈ C ∪ U := by
    have hdP := (facts hP (supported_eleven (e := n.factorization 11)) E).1
      d hd hd2 (by simpa using hd11) r hrP hdSucc
    by_cases hdC : d ∈ C
    · exact Finset.mem_union_left _ hdC
    · have hdNe : d ≠ r := by
        rintro rfl
        exact hd.not_dvd_one ((Nat.dvd_add_right (dvd_refl d)).mp hdSucc)
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hdNe, Finset.mem_sdiff.mpr ⟨hdP, hdC⟩⟩)
  obtain ⟨a, j, haPos, F, hF, hShape⟩ :=
    successor_shape_for_core hP E hm4 he4 hAllP hAllFree hAllNoEleven hAllCover hrP hrOutAll hFactors
  let A := ∏ p ∈ F, p
  have hPrime (p : ℕ) (hp : p ∈ F) : p.Prime ∧ p ≠ 2 := hP p (hAllP (hAllFree (hF hp)))
  have hAPos : 0 < A := Finset.prod_pos fun p hp => (hPrime p hp).1.pos
  have hOddA : ¬ (2 : ℕ) ∣ A := by
    apply Nat.prime_two.prime.not_dvd_finsetProd
    intro p hp hp2
    exact (hPrime p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hPrime p hp).1).mp hp2).symm
  have hOddEleven : ¬ (2 : ℕ) ∣ 11 ^ j := fun hDiv =>
    (by decide : ¬ (2 : ℕ) ∣ 11) (Nat.prime_two.dvd_of_dvd_pow hDiv)
  have hOddPart : ¬ (2 : ℕ) ∣ 11 ^ j * A := fun hDiv =>
    (Nat.prime_two.dvd_mul.mp hDiv).elim hOddEleven hOddA
  have hElevenPos : 0 < (11 : ℕ) ^ j := Nat.pow_pos (by decide)
  have hShape' : r + 1 = 2 ^ a * (11 ^ j * A) := by simpa only [A, Nat.mul_assoc] using hShape
  have hTwoPos : 0 < (2 : ℕ) ^ a := Nat.pow_pos (by decide)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha : padicValNat 2 (r + 1) = a := by
    rw [hShape', padicValNat.mul hTwoPos.ne' (Nat.mul_pos hElevenPos hAPos).ne',
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hOddPart, add_zero]
  have hqShape : q = 11 ^ j * A := Nat.eq_of_mul_eq_mul_left hTwoPos (by
    rw [ha] at hPow
    exact hPow.symm.trans hShape')
  exact ⟨j, F, ha.symm ▸ haPos, hF, hAPos, hqShape⟩

/-- If the odd successor part is smaller than the product of the least
exterior and least free core prime, its factors other than eleven lie
entirely in the free core or consist of one exterior prime. -/
theorem core45_exterior_odd_part_core_or_single {n b r q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    r ∈ T → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q →
      q < 25364273089539473407 * 907039141 →
      ∃ j A : ℕ, 0 < A ∧ A ≤ q ∧ q = 11 ^ j * A ∧
        ((∃ F : Finset ℕ, F ⊆ free b ∧ A = ∏ p ∈ F, p) ∨ A ∈ T) := by
  intro P T hr hPow hQ
  let U := T.erase r
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hUT : U ⊆ T := Finset.erase_subset _ _
  have hUP : U ⊆ P := fun d hd => (Finset.mem_sdiff.mp (hUT hd)).1
  obtain ⟨j, F, _, hF, hAPos, hqShape⟩ :=
    core45_exterior_successor_factorization h hS hm4 he4 hb hCore hr hPow
  let A := ∏ p ∈ F, p
  have hElevenPos : 0 < (11 : ℕ) ^ j := Nat.pow_pos (by decide)
  have hALe : A ≤ q :=
    (Nat.le_mul_of_pos_left A hElevenPos).trans_eq hqShape.symm
  have hUFloor (p : ℕ) (hp : p ∈ U) : 25364273089539473407 ≤ p :=
    (floor_and_cases_of_balance hP E hm4 he4 hb hCP p (hUP hp) (Finset.mem_sdiff.mp (hUT hp)).2).1
  have hProductLower (R : Finset ℕ) (hR : R ⊆ F) :
      907039141 ^ R.card ≤ ∏ p ∈ R, p := by
    rw [← Finset.prod_const (s := R)]
    apply Finset.prod_le_prod'
    intro p hp
    rcases Finset.mem_union.mp (hF (hR hp)) with hpFree | hpU
    · exact free_lower b hb p hpFree
    · exact (by decide : 907039141 ≤ 25364273089539473407).trans (hUFloor p hpU)
  refine ⟨j, A, hAPos, hALe, hqShape, ?_⟩
  by_cases hExterior : ∃ d ∈ F, d ∈ U
  · obtain ⟨d, hdF, hdU⟩ := hExterior
    let R := F.erase d
    have hProductSplit : d * (∏ p ∈ R, p) = A := Finset.mul_prod_erase F (fun p => p) hdF
    have hEmpty : R = ∅ := by
      by_contra hNotEmpty
      have hRCard : 1 ≤ R.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hNotEmpty)
      have hRestFloor : 907039141 ≤ ∏ p ∈ R, p :=
        (show (907039141 : ℕ) ^ 1 ≤ 907039141 ^ R.card from
          Nat.pow_le_pow_right (by decide) hRCard).trans (hProductLower R (Finset.erase_subset _ _))
      have hLower := Nat.mul_le_mul (hUFloor d hdU) hRestFloor
      rw [hProductSplit] at hLower
      exact hQ.not_ge (hLower.trans hALe)
    have hdA : d = A := by simpa only [hEmpty, Finset.prod_empty, mul_one] using hProductSplit
    exact Or.inr (hdA ▸ hUT hdU)
  · have hFCore : F ⊆ free b := fun d hd =>
      (Finset.mem_union.mp (hF hd)).resolve_right (fun hdU => hExterior ⟨d, hd, hdU⟩)
    exact Or.inl ⟨F, hFCore, rfl⟩

/-- Below this odd-part cutoff, at most two free core factors or a single
exterior prime can occur besides the power of eleven. -/
theorem core45_exterior_odd_part_shape_through_4e26 {n b r q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    r ∈ T → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q → q ≤ 4 * 10 ^ 26 →
      ∃ j A : ℕ, j ≤ 25 ∧
        (A ∈ farTwoFreeMultiplierList ∨ (A ∈ T ∧ A ≤ 4 * 10 ^ 26)) ∧
        q = 11 ^ j * A := by
  intro P T hr hPow hQ
  have hQSmall := hQ.trans_lt (by decide : 4 * 10 ^ 26 < 25364273089539473407 * 907039141)
  obtain ⟨j, A, hAPos, hALe, hqShape, hCase⟩ :=
    core45_exterior_odd_part_core_or_single h hS hm4 he4 hb hCore hr hPow hQSmall
  have hj : j ≤ 25 := by
    by_contra! hLarge
    have hLower : (11 : ℕ) ^ 26 ≤ q := by
      rw [hqShape]
      exact (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hLarge).trans
        (Nat.le_mul_of_pos_right _ hAPos)
    exact (not_le_of_gt (by decide : 4 * 10 ^ 26 < (11 : ℕ) ^ 26)) (hLower.trans hQ)
  refine ⟨j, A, hj, ?_, hqShape⟩
  rcases hCase with ⟨F, hFCore, rfl⟩ | hAT
  · have hCard : F.card ≤ 2 := by
      by_contra! hLarge
      have hProduct : (907039141 : ℕ) ^ F.card ≤ ∏ p ∈ F, p := by
        rw [← Finset.prod_const (s := F)]
        exact Finset.prod_le_prod' fun d hd => free_lower b hb d (hFCore hd)
      have hLower := (Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) hLarge).trans hProduct
      exact (not_le_of_gt (by decide : 4 * 10 ^ 26 < (907039141 : ℕ) ^ 3))
        (hLower.trans (hALe.trans hQ))
    exact Or.inl (far_two_free_multiplier_mem hb hFCore hCard)
  · exact Or.inr ⟨hAT, hALe.trans hQ⟩

#print axioms core45_exterior_successor_factorization
#print axioms core45_exterior_odd_part_core_or_single
#print axioms core45_exterior_odd_part_shape_through_4e26

end OMA.Erdos1052Z11OddPartShapeThrough4e26
