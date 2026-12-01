import Erdos1052Z11FarTenthSuccessorShape
import Erdos1052Z11FarSmallBinaryOneExteriorSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTerminalWindowShapes4009

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open OMA.Erdos1052Z11FarTenthSuccessorShape (far_nine_prime_list_floor)
open private free free_lower from Erdos1052Z11Core45FarSieveData

/-- In the wider terminal window, two exterior factors leave no room for
a free core factor. A single exterior factor allows at most two free factors. -/
theorem far_terminal_window_shapes_4009 {b j q : ℕ} {F D U : Finset ℕ}
    (hb : b ∈ partners) (hDU : D ⊆ U) (hUCatalog : ∀ p ∈ U, p ∈ farNinePrimeList)
    (hF : F ⊆ free b) (hqPos : 0 < q)
    (hq : q = 11 ^ j * (∏ p ∈ F, p) * (∏ p ∈ D, p))
    (hQCap : q ≤ 174453670886172399589153251066476186022133777) :
    j ≤ 42 ∧
      ((q = 11 ^ j * (∏ p ∈ F, p) ∧
          (∏ p ∈ F, p) ≤ 174453670886172399589153251066476186022133777 ∧ F.card ≤ 4) ∨
        (∃ d ∈ farNinePrimeList, ∃ A ∈ farTwoFreeMultiplierList,
          q = 11 ^ j * (A * d) ∧ A * d ≤ 174453670886172399589153251066476186022133777) ∨
        (∃ d ∈ farNinePrimeList, ∃ d' ∈ farNinePrimeList, d < d' ∧
          q = 11 ^ j * (d * d') ∧ d * d' ≤ 174453670886172399589153251066476186022133777 ∧
            F = ∅)) := by
  let A := ∏ p ∈ F, p
  let B := ∏ p ∈ D, p
  have hEq : q = (11 : ℕ) ^ j * (A * B) := by
    simpa only [A, B, Nat.mul_assoc] using hq
  have hPos : 0 < A * B :=
    Nat.pos_of_mul_pos_left (show 0 < (11 : ℕ) ^ j * (A * B) from hEq ▸ hqPos)
  have hAPos : 0 < A := Nat.pos_of_mul_pos_right hPos
  have hABCap : A * B ≤ 174453670886172399589153251066476186022133777 := by
    have hLe : A * B ≤ q := by
      rw [hEq]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    exact hLe.trans hQCap
  have hJLe : (11 : ℕ) ^ j ≤ q := by
    rw [hEq]
    exact Nat.le_mul_of_pos_right _ hPos
  have hALower : (907039141 : ℕ) ^ F.card ≤ A := by
    change (907039141 : ℕ) ^ F.card ≤ ∏ p ∈ F, p
    rw [← Finset.prod_const (s := F)]
    exact Finset.prod_le_prod' fun p hp => free_lower b hb p (hF hp)
  have hCatD (d : ℕ) (hd : d ∈ D) : d ∈ farNinePrimeList := hUCatalog d (hDU hd)
  have hDFloor (d : ℕ) (hd : d ∈ D) : 58922351164924629223 ≤ d :=
    far_nine_prime_list_floor (hCatD d hd)
  have hBLower : (58922351164924629223 : ℕ) ^ D.card ≤ B := by
    change (58922351164924629223 : ℕ) ^ D.card ≤ ∏ p ∈ D, p
    rw [← Finset.prod_const (s := D)]
    exact Finset.prod_le_prod' hDFloor
  have hj : j ≤ 42 := by
    by_contra! hLarge
    have hPow : (11 : ℕ) ^ 43 ≤ 11 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by decide +kernel :
      174453670886172399589153251066476186022133777 < (11 : ℕ) ^ 43).not_ge
      (hPow.trans (hJLe.trans hQCap))
  have hDCard : D.card ≤ 2 := by
    by_contra! hMany
    have hBLo : (58922351164924629223 : ℕ) ^ 3 ≤ B :=
      (Nat.pow_le_pow_right (by decide) (by omega)).trans hBLower
    have hTooLarge := hBLo.trans ((Nat.le_mul_of_pos_left B hAPos).trans hABCap)
    exact (by decide +kernel :
      174453670886172399589153251066476186022133777 < (58922351164924629223 : ℕ) ^ 3).not_ge
      hTooLarge
  refine ⟨hj, ?_⟩
  have hCases : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
  rcases hCases with hZero | hOne | hTwo
  · have hB : B = 1 := by
      simp only [B, Finset.card_eq_zero.mp hZero, Finset.prod_empty]
    have hACap : A ≤ 174453670886172399589153251066476186022133777 := by
      simpa only [hB, Nat.mul_one] using hABCap
    have hFCard : F.card ≤ 4 := by
      by_contra! hMany
      have hLower : (907039141 : ℕ) ^ 5 ≤ A :=
        (Nat.pow_le_pow_right (by decide) (by omega)).trans hALower
      exact (by decide +kernel :
        174453670886172399589153251066476186022133777 < (907039141 : ℕ) ^ 5).not_ge
        (hLower.trans hACap)
    exact Or.inl ⟨by simpa only [hB, Nat.mul_one] using hEq, hACap, hFCard⟩
  · obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hOne
    have hdD : d ∈ D := hd.symm ▸ Finset.mem_singleton_self d
    have hB : B = d := by simp only [B, hd, Finset.prod_singleton]
    have hFloor : 58922351164924629223 ≤ B := hB.symm ▸ hDFloor d hdD
    have hFCard : F.card ≤ 2 := by
      by_contra! hMany
      have hAPow : (907039141 : ℕ) ^ 3 ≤ A :=
        (Nat.pow_le_pow_right (by decide) (by omega)).trans hALower
      have hLower := Nat.mul_le_mul hAPow hFloor
      exact (by decide +kernel :
        174453670886172399589153251066476186022133777 <
          (907039141 : ℕ) ^ 3 * 58922351164924629223).not_ge (hLower.trans hABCap)
    refine Or.inr (Or.inl ⟨d, hCatD d hdD, A, far_two_free_multiplier_mem hb hF hFCard, ?_, ?_⟩)
    · simpa only [hB] using hEq
    · simpa only [hB] using hABCap
  · have hFEmpty : F = ∅ := by
      by_contra hNonempty
      have hFPos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hNonempty)
      have hALo : 907039141 ≤ A := by
        simpa only [pow_one] using
          ((Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) hFPos).trans hALower)
      have hBLo : (58922351164924629223 : ℕ) ^ 2 ≤ B := hTwo ▸ hBLower
      have hLower := Nat.mul_le_mul hALo hBLo
      exact (by decide +kernel :
        174453670886172399589153251066476186022133777 <
          907039141 * (58922351164924629223 : ℕ) ^ 2).not_ge (hLower.trans hABCap)
    have hA : A = 1 := by simp only [A, hFEmpty, Finset.prod_empty]
    obtain ⟨x, y, hNe, hD⟩ := Finset.card_eq_two.mp hTwo
    have hx : x ∈ D := hD.symm ▸ Finset.mem_insert_self x {y}
    have hy : y ∈ D := hD.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hxNot : x ∉ ({y} : Finset ℕ) := fun hp => hNe (Finset.mem_singleton.mp hp)
    have hxy : B = x * y := by
      simp only [B, hD, Finset.prod_insert hxNot, Finset.prod_singleton]
    obtain ⟨d, d', hd, hd', hOrder, hPair⟩ :
        ∃ d d', d ∈ D ∧ d' ∈ D ∧ d < d' ∧ B = d * d' := by
      rcases lt_or_gt_of_ne hNe with hLt | hGt
      · exact ⟨x, y, hx, hy, hLt, hxy⟩
      · exact ⟨y, x, hy, hx, hGt, hxy.trans (Nat.mul_comm x y)⟩
    refine Or.inr (Or.inr ⟨d, hCatD d hd, d', hCatD d' hd', hOrder, ?_, ?_, hFEmpty⟩)
    · simpa only [hA, Nat.one_mul, hPair] using hEq
    · simpa only [hA, Nat.one_mul, hPair] using hABCap

#print axioms far_terminal_window_shapes_4009

end OMA.Erdos1052Z11FarTerminalWindowShapes4009
