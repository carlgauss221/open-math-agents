import Erdos1052Z11Core45FarSieveData
import Erdos1052Z11NearSixSuccessorShapes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLateSuccessorShapes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData
open private bounded_successor_exponents from Erdos1052Z11NearSixSuccessorShapes

set_option maxRecDepth 12000
set_option maxHeartbeats 2800000

/-- Below the short ninth cutoff, a supported successor uses a core
multiplier, one earlier exterior, or twice the product of one of each. -/
theorem far_late_successor_shape {m e b x : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hUP : U ⊆ P) (hUFloor : ∀ d ∈ U, 58922351164924629223 ≤ d)
    (hxP : x ∈ P) (hxOut : x ∉ coreWith2179742219647188991 b ∪ U)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ x + 1 →
      q ∈ coreWith2179742219647188991 b ∪ U)
    (hxHi : x < 180000000000000000000000000000) :
    (∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ j ≤ 27 ∧ F ⊆ free b ∧
      x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
    (∃ d ∈ U, ∃ a j : ℕ, 1 ≤ a ∧ j ≤ 8 ∧ x + 1 = 2 ^ a * 11 ^ j * d) ∨
    (∃ d ∈ U, ∃ f ∈ free b, x + 1 = 2 * d * f) := by
  let C := coreWith2179742219647188991 b
  let K : ℕ := 180000000000000000000000000000
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  have hAllP : C ∪ U ⊆ P := Finset.union_subset hCore hUP
  have hAllFree : free b ∪ U ⊆ C ∪ U :=
    Finset.union_subset_union hFree (Finset.Subset.refl U)
  have hAllNoEleven : 11 ∉ free b ∪ U := by
    intro h
    rcases Finset.mem_union.mp h with hFreeMem | hUMem
    · exact hNoEleven hFreeMem
    · have hFloor := hUFloor 11 hUMem
      omega
  have hAllCover : ∀ d ∈ C ∪ U,
      d = 5 ∨ d = 61 ∨ d ∈ free b ∪ U ∨ ∃ q ∈ C ∪ U, d ∣ q + 1 := by
    intro d hd
    rcases Finset.mem_union.mp hd with hdC | hdU
    · rcases hCover d hdC with hFive | hSixtyOne | hdFree | ⟨q, hq, hDiv⟩
      · exact Or.inl hFive
      · exact Or.inr (Or.inl hSixtyOne)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hdFree)))
      · exact Or.inr (Or.inr (Or.inr ⟨q, Finset.mem_union_left _ hq, hDiv⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hdU)))
  obtain ⟨a, j, ha, F, hF, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hAllP hAllFree hAllNoEleven hAllCover hxP hxOut hFactors
  have hFFloor (d : ℕ) (hd : d ∈ F) : 907039141 ≤ d := by
    rcases Finset.mem_union.mp (hF hd) with hdFree | hdU
    · exact free_lower b hb d hdFree
    · exact (by decide : 907039141 ≤ 58922351164924629223).trans (hUFloor d hdU)
  have hBound : 2 ^ a * 11 ^ j * (∏ d ∈ F, d) ≤ K := hEq ▸ Nat.succ_le_of_lt hxHi
  have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right Nat.zero_lt_two ha
  have hTwice : 2 * (∏ d ∈ F, d) ≤ K :=
    (Nat.mul_le_mul_right _ (hTwo.trans (Nat.le_mul_of_pos_right _
      (by positivity : 0 < (11 : ℕ) ^ j)))).trans hBound
  by_cases hEarlier : ∃ d ∈ F, d ∈ U
  · obtain ⟨d, hdF, hdU⟩ := hEarlier
    have hdFloor := hUFloor d hdU
    let R := F.erase d
    have hRSub : R ⊆ F := Finset.erase_subset _ _
    have hProdSplit : d * (∏ f ∈ R, f) = ∏ f ∈ F, f :=
      Finset.mul_prod_erase F (fun f => f) hdF
    have hRestBound : 2 * d * (∏ f ∈ R, f) ≤ K := by rwa [mul_assoc, hProdSplit]
    have hRestCard : R.card ≤ 1 := by
      by_contra! hLarge
      have hPower : (907039141 : ℕ) ^ 2 ≤ 907039141 ^ R.card :=
        Nat.pow_le_pow_right (by decide) hLarge
      have hProduct : (907039141 : ℕ) ^ R.card ≤ ∏ f ∈ R, f := by
        rw [← Finset.prod_const (s := R)]
        exact Finset.prod_le_prod' fun f hf => hFFloor f (hRSub hf)
      have hLower := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdFloor) (hPower.trans hProduct)
      exact (not_le_of_gt (by decide +kernel :
        K < 2 * 58922351164924629223 * (907039141 : ℕ) ^ 2)) (hLower.trans hRestBound)
    by_cases hEmpty : R = ∅
    · rw [hEmpty, Finset.prod_empty, mul_one] at hProdSplit
      rw [← hProdSplit] at hEq hBound
      have hExponents := bounded_successor_exponents (aMax := 31) (jMax := 8)
        ha hdFloor hBound (by decide +kernel) (by decide +kernel)
      exact Or.inr (Or.inl ⟨d, hdU, a, j, ha, hExponents.2, hEq⟩)
    · have hNonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      obtain ⟨f, hR⟩ := Finset.card_eq_one.mp (hRestCard.antisymm (Finset.card_pos.mpr hNonempty))
      have hfF : f ∈ F := hRSub (hR.symm ▸ Finset.mem_singleton_self f)
      rw [hR, Finset.prod_singleton] at hProdSplit hRestBound
      have hfFree : f ∈ free b := by
        refine (Finset.mem_union.mp (hF hfF)).resolve_right fun hfU => ?_
        have hLower := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdFloor) (hUFloor f hfU)
        exact (not_le_of_gt (by decide +kernel :
          K < 2 * 58922351164924629223 * 58922351164924629223)) (hLower.trans hRestBound)
      rw [← hProdSplit] at hEq hBound
      have hMixedFloor := Nat.mul_le_mul hdFloor (free_lower b hb f hfFree)
      obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents (aMax := 1) (jMax := 0)
        ha hMixedFloor hBound (by decide +kernel) (by decide +kernel)
      have haOne : a = 1 := by omega
      have hjZero : j = 0 := by omega
      refine Or.inr (Or.inr ⟨d, hdU, f, hfFree, ?_⟩)
      simpa only [haOne, hjZero, pow_one, pow_zero, mul_one, Nat.mul_assoc] using hEq
  · have hFCore : F ⊆ free b := fun d hd =>
      (Finset.mem_union.mp (hF hd)).resolve_right (fun hdU => hEarlier ⟨d, hd, hdU⟩)
    have hProdPos : 1 ≤ ∏ d ∈ F, d :=
      Finset.prod_pos fun d hd => (hP d (hAllP (hAllFree (hF hd)))).1.pos
    have hExponents := bounded_successor_exponents (aMax := 97) (jMax := 27)
      ha hProdPos hBound (by decide +kernel) (by decide +kernel)
    exact Or.inl ⟨a, j, F, ha, hExponents.2, hFCore, hEq⟩

/-- If none of the preceding exteriors divides the eighth successor, its
shape uses only free core factors and the powers bounded here. -/
theorem far_eighth_core_shape_of_no_exterior_factor {m e b x : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hxP : x ∈ P) (hxOut : x ∉ coreWith2179742219647188991 b ∪ U)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ x + 1 →
      q ∈ coreWith2179742219647188991 b ∪ U)
    (hxHi : x < 11000000000000000000000000000)
    (hNo : ∀ d ∈ U, ¬ d ∣ x + 1) :
    ∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 93 ∧ j ≤ 26 ∧ F ⊆ free b ∧
      x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d := by
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  have hxCore : x ∉ coreWith2179742219647188991 b :=
    fun hx => hxOut (Finset.mem_union_left _ hx)
  have hCoreFactors (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hqDvd : q ∣ x + 1) :
      q ∈ coreWith2179742219647188991 b :=
    (Finset.mem_union.mp (hFactors q hq hq2 hq11 hqDvd)).resolve_right
      (fun hqU => hNo q hqU hqDvd)
  obtain ⟨a, j, ha, F, hF, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hCore hFree hNoEleven hCover hxP hxCore hCoreFactors
  have hProdPos : 1 ≤ ∏ d ∈ F, d :=
    Finset.prod_pos fun d hd => (hP d (hCore (hFree (hF hd)))).1.pos
  have hBound : 2 ^ a * 11 ^ j * (∏ d ∈ F, d) ≤ 11000000000000000000000000000 :=
    hEq ▸ Nat.succ_le_of_lt hxHi
  obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents (aMax := 93) (jMax := 26)
    ha hProdPos hBound (by decide +kernel) (by decide +kernel)
  exact ⟨a, j, F, ha, haMax, hjMax, hF, hEq⟩

/-- An exterior at or above the eighth-prime floor is too large to be
the exterior factor in a mixed ninth successor. -/
theorem far_late_mixed_not_of_big_source {b x d f : ℕ} (hb : b ∈ partners)
    (hxHi : x < 180000000000000000000000000000)
    (hdFloor : 177917354031751407391 ≤ d) (hf : f ∈ free b) :
    x + 1 ≠ 2 * d * f := by
  intro hEq
  have hBound : 2 * d * f ≤ 180000000000000000000000000000 := hEq ▸ Nat.succ_le_of_lt hxHi
  have hLower := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdFloor) (free_lower b hb f hf)
  exact (not_le_of_gt (by decide +kernel :
    180000000000000000000000000000 < 2 * 177917354031751407391 * 907039141)) (hLower.trans hBound)

#print axioms far_late_successor_shape
#print axioms far_eighth_core_shape_of_no_exterior_factor
#print axioms far_late_mixed_not_of_big_source

end OMA.Erdos1052Z11FarLateSuccessorShapes
