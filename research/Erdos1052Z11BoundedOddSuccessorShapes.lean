import Erdos1052Z11FarSmallBinaryOneExteriorSupport
import Erdos1052Z11ThreeFreeMultipliers
import Erdos1052Z11WeightedExteriorAfterCore45
import Erdos1052Z11ExteriorSuccessorOddSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BoundedOddSuccessorShapes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open OMA.Erdos1052Z11ThreeFreeMultipliers (farThreeFreeMultiplierList far_three_free_multiplier_mem)
open OMA.Erdos1052Z11ExteriorSuccessorOddSupport (prime_dvd_successor_iff_dvd_odd_part)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

private theorem three_free_product_lower {b : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hF : F ⊆ free b) (hCard : F.card = 3) :
    4182967753219401692829174181 ≤ ∏ p ∈ F, p := by
  have hChecked : ∀ b ∈ partners, ∀ F ∈ (free b).powersetCard 3,
      4182967753219401692829174181 ≤ ∏ p ∈ F, p := by
    decide +kernel
  exact hChecked b hb F (Finset.mem_powersetCard.mpr ⟨hF, hCard⟩)

private theorem core45_odd_successor_support_of_lt_free_exterior_product {n b r q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    r ∈ T → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q → q < 25364273089539473407 * 907039141 →
      (∃ (j : ℕ) (F : Finset ℕ), F ⊆ free b ∧ q = 11 ^ j * ∏ p ∈ F, p) ∨
      (∃ j d : ℕ, d ∈ T ∧ d < r ∧ q = 11 ^ j * d) := by
  intro P T hr hPow hQ
  let C := coreWith2179742219647188991 b
  let D := T.filter (fun p => p ∣ q)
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
  by_cases hCoreOnly : F ⊆ free b
  · exact Or.inl ⟨j, F, hCoreOnly, hqShape⟩
  · obtain ⟨d, hdF, hdFree⟩ := Finset.not_subset.mp hCoreOnly
    have hdD := (Finset.mem_union.mp (hF hdF)).resolve_left hdFree
    have hdT := (Finset.mem_filter.mp hdD).1
    have hFloor (p : ℕ) (hp : p ∈ T) : 25364273089539473407 ≤ p := by
      obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp hp
      exact (floor_and_cases_of_balance hP E hm4 he4 hb hCP p hpP hpC).1
    have hdLo := hFloor d hdT
    have hFactorFloor (p : ℕ) (hp : p ∈ F) : 907039141 ≤ p := by
      rcases Finset.mem_union.mp (hF hp) with hpFree | hpD
      · exact free_lower b hb p hpFree
      · exact (by decide : (907039141 : ℕ) ≤ 25364273089539473407).trans
          (hFloor p (Finset.mem_filter.mp hpD).1)
    have hqPos : 0 < q := by
      rw [hqShape]
      exact Nat.mul_pos hElevenPos hAPos
    have hFactorDvd (p : ℕ) (hp : p ∈ F) : p ∣ q := by
      rw [hqShape]
      exact (Finset.dvd_prod_of_mem (fun t : ℕ => t) hp).trans (dvd_mul_left _ _)
    have hSingle : F = {d} := by
      refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hdF)
      intro p hp
      apply Finset.mem_singleton.mpr
      by_contra hpNe
      have hCoprime := (Nat.coprime_primes (hPrime d hdF).1 (hPrime p hp).1).mpr
        (fun hEq => hpNe hEq.symm)
      have hDvd := hCoprime.mul_dvd_of_dvd_of_dvd (hFactorDvd d hdF) (hFactorDvd p hp)
      have hLower : (25364273089539473407 : ℕ) * 907039141 ≤ q :=
        (Nat.mul_le_mul hdLo (hFactorFloor p hp)).trans (Nat.le_of_dvd hqPos hDvd)
      exact hQ.not_ge hLower
    have hqSingle : q = 11 ^ j * d := by
      simpa only [A, hSingle, Finset.prod_singleton] using hqShape
    have hdSucc := (prime_dvd_successor_iff_dvd_odd_part (hPrime d hdF).1 (hPrime d hdF).2 hPow).2
      (hFactorDvd d hdF)
    have hdLe := Nat.le_of_dvd (Nat.succ_pos r) hdSucc
    have hdNe : d ≠ r := fun hEq => hrNotD (hEq ▸ hdD)
    have hrOdd := Nat.odd_iff.mp (hrPrime.odd_of_ne_two hrTwo)
    have hdOdd := Nat.odd_iff.mp ((hPrime d hdF).1.odd_of_ne_two (hPrime d hdF).2)
    exact Or.inr ⟨j, d, hdT, by omega, hqSingle⟩

/-- Below the product of the exterior floor and the least free factor, an odd
successor part uses at most three free core factors or one smaller exterior prime. -/
theorem core45_odd_successor_shapes_of_lt_free_exterior_product {n b r q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    r ∈ T → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q → q < 25364273089539473407 * 907039141 →
      (∃ j A : ℕ, A ∈ farThreeFreeMultiplierList ∧ q = 11 ^ j * A) ∨
      (∃ j d : ℕ, d ∈ T ∧ d < r ∧ q = 11 ^ j * d) := by
  intro P T hr hPow hQ
  rcases core45_odd_successor_support_of_lt_free_exterior_product h hS hm4 he4 hb hCore hr hPow hQ
    with ⟨j, F, hF, hq⟩ | hExterior
  · have hProdLe : (∏ p ∈ F, p) ≤ q := by
      rw [hq]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have hProd := hProdLe.trans_lt hQ
    have hCard : F.card ≤ 3 := by
      by_contra! hMany
      have hProduct : (907039141 : ℕ) ^ F.card ≤ ∏ p ∈ F, p := by
        rw [← Finset.prod_const (s := F)]
        exact Finset.prod_le_prod' fun p hp => free_lower b hb p (hF hp)
      have hLower : (907039141 : ℕ) ^ 4 ≤ ∏ p ∈ F, p :=
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hMany)).trans hProduct
      exact hProd.not_ge ((by decide +kernel :
        (25364273089539473407 : ℕ) * 907039141 ≤ 907039141 ^ 4).trans hLower)
    exact Or.inl ⟨j, _, far_three_free_multiplier_mem hb hF hCard hProd, hq⟩
  · exact Or.inr hExterior

/-- Below the least product of three distinct free factors, an odd successor part uses
at most two free core factors or a single smaller exterior prime, besides
its power of eleven. -/
theorem core45_odd_successor_shapes_of_lt_three_free_product {n b r q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    r ∈ T → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q → q < 4182967753219401692829174181 →
      (∃ j A : ℕ, A ∈ farTwoFreeMultiplierList ∧ q = 11 ^ j * A) ∨
      (∃ j d : ℕ, d ∈ T ∧ d < r ∧ q = 11 ^ j * d) := by
  intro P T hr hPow hQ
  have hWide := hQ.trans_le (by decide +kernel :
    (4182967753219401692829174181 : ℕ) ≤ 25364273089539473407 * 907039141)
  rcases core45_odd_successor_support_of_lt_free_exterior_product h hS hm4 he4 hb hCore hr hPow hWide
    with ⟨j, F, hF, hq⟩ | hExterior
  · have hCard : F.card ≤ 2 := by
      by_contra! hMany
      obtain ⟨B, hB, hBCard⟩ := Finset.exists_subset_card_eq (show 3 ≤ F.card by omega)
      have hTriple := three_free_product_lower hb (hB.trans hF) hBCard
      have hPos : 0 < (∏ p ∈ F, p) := Finset.prod_pos fun p hp =>
        (by decide : 0 < (907039141 : ℕ)).trans_le (free_lower b hb p (hF hp))
      have hProduct := Nat.le_of_dvd hPos (Finset.prod_dvd_prod_of_subset B F id hB)
      have hLower : 4182967753219401692829174181 ≤ q := by
        rw [hq]
        exact hTriple.trans (hProduct.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))
      exact hQ.not_ge hLower
    exact Or.inl ⟨j, _, far_two_free_multiplier_mem hb hF hCard, hq⟩
  · exact Or.inr hExterior

/-- Below the cube of the least free core factor, an odd successor part uses
at most two free core factors or a single smaller exterior prime, besides
its power of eleven. -/
theorem core45_odd_successor_shapes_of_lt_free_cube {n b r q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    r ∈ T → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q → q < 907039141 ^ 3 →
      (∃ j A : ℕ, A ∈ farTwoFreeMultiplierList ∧ q = 11 ^ j * A) ∨
      (∃ j d : ℕ, d ∈ T ∧ d < r ∧ q = 11 ^ j * d) := by
  intro P T hr hPow hQ
  exact core45_odd_successor_shapes_of_lt_three_free_product h hS hm4 he4 hb hCore hr hPow
    (hQ.trans_le (by decide +kernel))

/-- An odd successor part at most 10^23 uses at most two free core factors,
or a single smaller exterior prime, besides its power of eleven. -/
theorem core45_bounded_odd_successor_shapes {n b r q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    r ∈ T → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q → q ≤ 10 ^ 23 →
      (∃ j A : ℕ, j ≤ 22 ∧ A ∈ farTwoFreeMultiplierList ∧ q = 11 ^ j * A) ∨
      (∃ j d : ℕ, j ≤ 3 ∧ d ∈ T ∧ d < r ∧ q = 11 ^ j * d) := by
  intro P T hr hPow hQ
  have hWide := hQ.trans_lt (by decide +kernel : (10 : ℕ) ^ 23 < 907039141 ^ 3)
  rcases core45_odd_successor_shapes_of_lt_free_cube h hS hm4 he4 hb hCore hr hPow hWide with
    ⟨j, A, hA, hq⟩ | ⟨j, d, hdT, hdLt, hq⟩
  · have hqPos : 0 < q := Nat.pos_of_ne_zero fun hZero =>
      Nat.succ_ne_zero r (by simpa only [hZero, Nat.mul_zero] using hPow)
    have hAPos : 0 < A := Nat.pos_of_ne_zero fun hZero =>
      hqPos.ne' (by simpa only [hZero, Nat.mul_zero] using hq)
    have hj : j ≤ 22 := by
      by_contra! hjLarge
      have hLower : (11 : ℕ) ^ 23 ≤ q := by
        rw [hq]
        exact (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (Nat.succ_le_of_lt hjLarge)).trans
          (Nat.le_mul_of_pos_right _ hAPos)
      exact (by decide +kernel : (10 : ℕ) ^ 23 < 11 ^ 23).not_ge (hLower.trans hQ)
    exact Or.inl ⟨j, A, hj, hA, hq⟩
  · obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
    obtain ⟨hdP, hdC⟩ := Finset.mem_sdiff.mp hdT
    have hdLo := (floor_and_cases_of_balance hP E hm4 he4 hb hCP d hdP hdC).1
    have hj : j ≤ 3 := by
      by_contra! hjLarge
      have hLower : (11 : ℕ) ^ 4 * 25364273089539473407 ≤ q := by
        rw [hq]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hjLarge)) hdLo
      exact (by decide +kernel : (10 : ℕ) ^ 23 < 11 ^ 4 * 25364273089539473407).not_ge
        (hLower.trans hQ)
    exact Or.inr ⟨j, d, hj, hdT, hdLt, hq⟩

#print axioms core45_odd_successor_shapes_of_lt_free_exterior_product
#print axioms core45_odd_successor_shapes_of_lt_three_free_product
#print axioms core45_odd_successor_shapes_of_lt_free_cube
#print axioms core45_bounded_odd_successor_shapes

end OMA.Erdos1052Z11BoundedOddSuccessorShapes
