import Erdos1052Z11Core45FarSieveData
import Erdos1052Z11FarFirstNineValuationBounds
import Erdos1052Z11DivisorsAfterSmall1289301463Source
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSmallBinarySuccessorShapes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private successor_exponent_one from Erdos1052Z11FarFirstNineValuationBounds

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 512

/-- A small exterior with supported successor and binary valuation one has
three forms according to the number of exterior successor factors. -/
theorem small_binary_successor_shape_for_cover_of_factors {m e x : ℕ} {P C K U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hCore : C ⊆ P) (hFree : K ⊆ C) (hNoEleven : 11 ∉ K)
    (hCover : ∀ d ∈ C, d = 5 ∨ d = 61 ∨ d ∈ K ∨ ∃ q ∈ C, d ∣ q + 1)
    (hCoreFloor : ∀ d ∈ K, 907039141 ≤ d)
    (hU : U ⊆ P \ C) (hUFloor : ∀ d ∈ U, 58922351164924629223 ≤ d)
    (hx : x ∈ P \ (C ∪ U))
    (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 → r ∈ C ∪ U)
    (hxHi : x + 1 ≤ 10 ^ 45) (hxFour : 4 ∣ x - 1) :
    (∃ (j : ℕ) (F : Finset ℕ), j ≤ 42 ∧ F ⊆ K ∧ F.card ≤ 4 ∧
      x + 1 = 2 * 11 ^ j * ∏ f ∈ F, f) ∨
    (∃ d ∈ U, ∃ (j : ℕ) (F : Finset ℕ), j ≤ 23 ∧ F ⊆ K ∧ F.card ≤ 2 ∧
      x + 1 = 2 * 11 ^ j * d * ∏ f ∈ F, f) ∨
    (∃ d ∈ U, ∃ f ∈ U, d ≠ f ∧ ∃ j ≤ 4, x + 1 = 2 * 11 ^ j * d * f) := by
  let exteriorFloor : ℕ := 58922351164924629223
  let coreFloor : ℕ := 907039141
  have hUP : U ⊆ P := fun d hd => (Finset.mem_sdiff.mp (hU hd)).1
  have hAllP : C ∪ U ⊆ P := Finset.union_subset hCore hUP
  have hAllFree : K ∪ U ⊆ C ∪ U :=
    Finset.union_subset_union hFree (Finset.Subset.refl U)
  have hAllNoEleven : 11 ∉ K ∪ U := by
    intro h
    rcases Finset.mem_union.mp h with hFreeMem | hUMem
    · exact hNoEleven hFreeMem
    · have hFloor := hUFloor 11 hUMem
      omega
  have hAllCover : ∀ d ∈ C ∪ U,
      d = 5 ∨ d = 61 ∨ d ∈ K ∪ U ∨ ∃ q ∈ C ∪ U, d ∣ q + 1 := by
    intro d hd
    rcases Finset.mem_union.mp hd with hdC | hdU
    · rcases hCover d hdC with hFive | hSixtyOne | hdFree | ⟨q, hq, hDiv⟩
      · exact Or.inl hFive
      · exact Or.inr (Or.inl hSixtyOne)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hdFree)))
      · exact Or.inr (Or.inr (Or.inr ⟨q, Finset.mem_union_left _ hq, hDiv⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hdU)))
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  have hxTwo : 2 ≤ x := (hP x hxP).1.two_le
  obtain ⟨a, j, ha, F, hF, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hAllP hAllFree hAllNoEleven hAllCover hxP hxOut hFactors
  have haOne := successor_exponent_one (r := 11 ^ j * ∏ d ∈ F, d) hxTwo ha hxFour
    (by simpa only [Nat.mul_assoc] using hEq)
  let D := F ∩ U
  let R := F \ U
  have hRFree : R ⊆ K := fun d hd =>
    (Finset.mem_union.mp (hF (Finset.mem_sdiff.mp hd).1)).resolve_right (Finset.mem_sdiff.mp hd).2
  have hDProd : exteriorFloor ^ D.card ≤ ∏ d ∈ D, d := by
    rw [← Finset.prod_const (s := D)]
    exact Finset.prod_le_prod' fun d hd => hUFloor d (Finset.mem_inter.mp hd).2
  have hRProd : coreFloor ^ R.card ≤ ∏ f ∈ R, f := by
    rw [← Finset.prod_const (s := R)]
    exact Finset.prod_le_prod' fun f hf => hCoreFloor f (hRFree hf)
  have hSplit : (∏ d ∈ D, d) * (∏ f ∈ R, f) = ∏ d ∈ F, d :=
    Finset.prod_inter_mul_prod_sdiff F U (fun d => d)
  have hShape : x + 1 = 2 * 11 ^ j * (∏ d ∈ D, d) * (∏ f ∈ R, f) := by
    rw [Nat.mul_assoc, hSplit]
    simpa only [haOne, pow_one] using hEq
  have hBound : 2 * 11 ^ j * (∏ d ∈ D, d) * (∏ f ∈ R, f) ≤ 10 ^ 45 := hShape ▸ hxHi
  have hLower {i k l : ℕ} (hi : i ≤ D.card) (hk : k ≤ R.card) (hl : l ≤ j) :
      2 * 11 ^ l * exteriorFloor ^ i * coreFloor ^ k ≤ 10 ^ 45 := by
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hl
    have hDLower := (Nat.pow_le_pow_right (by decide : 0 < exteriorFloor) hi).trans hDProd
    have hRLower := (Nat.pow_le_pow_right (by decide : 0 < coreFloor) hk).trans hRProd
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hPow) hDLower) hRLower).trans hBound
  have hDCard : D.card ≤ 2 := by
    by_contra! hLarge
    exact (not_le_of_gt (by decide +kernel :
      (10 : ℕ) ^ 45 < 2 * 11 ^ 0 * exteriorFloor ^ 3 * coreFloor ^ 0))
      (hLower hLarge (Nat.zero_le _) (Nat.zero_le _))
  have hCases : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
  rcases hCases with hZero | hOne | hTwo
  · have hRCard : R.card ≤ 4 := by
      by_contra! hLarge
      exact (not_le_of_gt (by decide +kernel :
        (10 : ℕ) ^ 45 < 2 * 11 ^ 0 * exteriorFloor ^ 0 * coreFloor ^ 5))
        (hLower (Nat.zero_le _) hLarge (Nat.zero_le _))
    have hj : j ≤ 42 := by
      by_contra! hLarge
      exact (not_le_of_gt (by decide +kernel :
        (10 : ℕ) ^ 45 < 2 * 11 ^ 43 * exteriorFloor ^ 0 * coreFloor ^ 0))
        (hLower (Nat.zero_le _) (Nat.zero_le _) hLarge)
    rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty, mul_one] at hShape
    exact Or.inl ⟨j, R, hj, hRFree, hRCard, hShape⟩
  · have hRCard : R.card ≤ 2 := by
      by_contra! hLarge
      exact (not_le_of_gt (by decide +kernel :
        (10 : ℕ) ^ 45 < 2 * 11 ^ 0 * exteriorFloor ^ 1 * coreFloor ^ 3))
        (hLower hOne.ge hLarge (Nat.zero_le _))
    have hj : j ≤ 23 := by
      by_contra! hLarge
      exact (not_le_of_gt (by decide +kernel :
        (10 : ℕ) ^ 45 < 2 * 11 ^ 24 * exteriorFloor ^ 1 * coreFloor ^ 0))
        (hLower hOne.ge (Nat.zero_le _) hLarge)
    obtain ⟨d, hSingle⟩ := Finset.card_eq_one.mp hOne
    have hdD : d ∈ D := hSingle.symm ▸ Finset.mem_singleton_self d
    have hdU := (Finset.mem_inter.mp hdD).2
    rw [hSingle, Finset.prod_singleton] at hShape
    exact Or.inr (Or.inl ⟨d, hdU, j, R, hj, hRFree, hRCard, hShape⟩)
  · have hREmpty : R = ∅ := by
      apply Finset.card_eq_zero.mp
      by_contra hNonzero
      have hOneR : 1 ≤ R.card := by omega
      exact (not_le_of_gt (by decide +kernel :
        (10 : ℕ) ^ 45 < 2 * 11 ^ 0 * exteriorFloor ^ 2 * coreFloor ^ 1))
        (hLower hTwo.ge hOneR (Nat.zero_le _))
    have hj : j ≤ 4 := by
      by_contra! hLarge
      exact (not_le_of_gt (by decide +kernel :
        (10 : ℕ) ^ 45 < 2 * 11 ^ 5 * exteriorFloor ^ 2 * coreFloor ^ 0))
        (hLower hTwo.ge (Nat.zero_le _) hLarge)
    obtain ⟨d, f, hNe, hPair⟩ := Finset.card_eq_two.mp hTwo
    have hdD : d ∈ D := hPair.symm ▸ Finset.mem_insert_self d {f}
    have hfD : f ∈ D := hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f)
    refine Or.inr (Or.inr ⟨d, (Finset.mem_inter.mp hdD).2, f, (Finset.mem_inter.mp hfD).2, hNe, j, hj, ?_⟩)
    simpa only [hPair, Finset.prod_pair hNe, hREmpty, Finset.prod_empty, mul_one, Nat.mul_assoc] using hShape

/-- At a small exterior minimum with a successor of valuation one, the
available core factors and earlier exterior primes give three possible forms. -/
theorem small_binary_successor_shape_for_cover {m e x : ℕ} {P C K U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hCore : C ⊆ P) (hFree : K ⊆ C) (hNoEleven : 11 ∉ K)
    (hCover : ∀ d ∈ C, d = 5 ∨ d = 61 ∨ d ∈ K ∨ ∃ q ∈ C, d ∣ q + 1)
    (hCoreFloor : ∀ d ∈ K, 907039141 ≤ d)
    (hU : U ⊆ P \ C) (hUFloor : ∀ d ∈ U, 58922351164924629223 ≤ d)
    (hx : x ∈ P \ (C ∪ U)) (hxMin : ∀ q ∈ P \ (C ∪ U), x ≤ q)
    (hxHi : x + 1 ≤ 10 ^ 45) (hxFour : 4 ∣ x - 1) :
    (∃ (j : ℕ) (F : Finset ℕ), j ≤ 42 ∧ F ⊆ K ∧ F.card ≤ 4 ∧
      x + 1 = 2 * 11 ^ j * ∏ f ∈ F, f) ∨
    (∃ d ∈ U, ∃ (j : ℕ) (F : Finset ℕ), j ≤ 23 ∧ F ⊆ K ∧ F.card ≤ 2 ∧
      x + 1 = 2 * 11 ^ j * d * ∏ f ∈ F, f) ∨
    (∃ d ∈ U, ∃ f ∈ U, d ≠ f ∧ ∃ j ≤ 4, x + 1 = 2 * 11 ^ j * d * f) := by
  have hxP := (Finset.mem_sdiff.mp hx).1
  have hxTwo : 2 ≤ x := (hP x hxP).1.two_le
  have hFactors := factors_in_core_of_lt_twice_floor hP E
    (fun q hqP hqOut => hxMin q (Finset.mem_sdiff.mpr ⟨hqP, hqOut⟩)) hxP
    (show x + 1 < 2 * x by omega)
  exact small_binary_successor_shape_for_cover_of_factors hP E hm4 he4 hCore hFree
    hNoEleven hCover hCoreFloor hU hUFloor hx hFactors hxHi hxFour

/-- Specialize the supported successor forms to either far core. -/
theorem far_small_binary_successor_shape_of_factors {m e b x : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hU : U ⊆ P \ coreWith2179742219647188991 b)
    (hUFloor : ∀ d ∈ U, 58922351164924629223 ≤ d)
    (hx : x ∈ P \ (coreWith2179742219647188991 b ∪ U))
    (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 →
      r ∈ coreWith2179742219647188991 b ∪ U)
    (hxHi : x + 1 ≤ 10 ^ 45) (hxFour : 4 ∣ x - 1) :
    (∃ (j : ℕ) (F : Finset ℕ), j ≤ 42 ∧ F ⊆ free b ∧ F.card ≤ 4 ∧
      x + 1 = 2 * 11 ^ j * ∏ f ∈ F, f) ∨
    (∃ d ∈ U, ∃ (j : ℕ) (F : Finset ℕ), j ≤ 23 ∧ F ⊆ free b ∧ F.card ≤ 2 ∧
      x + 1 = 2 * 11 ^ j * d * ∏ f ∈ F, f) ∨
    (∃ d ∈ U, ∃ f ∈ U, d ≠ f ∧ ∃ j ≤ 4, x + 1 = 2 * 11 ^ j * d * f) := by
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  exact small_binary_successor_shape_for_cover_of_factors hP E hm4 he4 hCore hFree hNoEleven hCover
    (free_lower b hb) hU hUFloor hx hFactors hxHi hxFour

/-- A small exterior minimum congruent to one modulo four has one factor
of two in its successor. The bounds on the other factors depend on whether
zero, one, or two of them are earlier exteriors. -/
theorem far_small_binary_successor_shape {m e b x : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hU : U ⊆ P \ coreWith2179742219647188991 b)
    (hUFloor : ∀ d ∈ U, 58922351164924629223 ≤ d)
    (hx : x ∈ P \ (coreWith2179742219647188991 b ∪ U))
    (hxMin : ∀ q ∈ P \ (coreWith2179742219647188991 b ∪ U), x ≤ q)
    (hxHi : x + 1 ≤ 10 ^ 45) (hxFour : 4 ∣ x - 1) :
    (∃ (j : ℕ) (F : Finset ℕ), j ≤ 42 ∧ F ⊆ free b ∧ F.card ≤ 4 ∧
      x + 1 = 2 * 11 ^ j * ∏ f ∈ F, f) ∨
    (∃ d ∈ U, ∃ (j : ℕ) (F : Finset ℕ), j ≤ 23 ∧ F ⊆ free b ∧ F.card ≤ 2 ∧
      x + 1 = 2 * 11 ^ j * d * ∏ f ∈ F, f) ∨
    (∃ d ∈ U, ∃ f ∈ U, d ≠ f ∧ ∃ j ≤ 4, x + 1 = 2 * 11 ^ j * d * f) := by
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  exact small_binary_successor_shape_for_cover hP E hm4 he4 hCore hFree hNoEleven hCover
    (free_lower b hb) hU hUFloor hx hxMin hxHi hxFour

#print axioms small_binary_successor_shape_for_cover_of_factors
#print axioms small_binary_successor_shape_for_cover
#print axioms far_small_binary_successor_shape_of_factors
#print axioms far_small_binary_successor_shape

end OMA.Erdos1052Z11FarSmallBinarySuccessorShapes
