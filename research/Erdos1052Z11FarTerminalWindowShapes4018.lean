import Erdos1052Z11FarTenthSuccessorShape
import Erdos1052Z11FarSmallBinaryOneExteriorSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTerminalWindowShapes4018

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open OMA.Erdos1052Z11FarTenthSuccessorShape (far_nine_prime_list_floor)
open private free free_lower from Erdos1052Z11Core45FarSieveData

/-- In the terminal window, the odd part contains at most one exterior
factor. If it contains one, there is room for at most two free core factors. -/
theorem far_terminal_window_shapes_4018 {b j q : ℕ} {F D U : Finset ℕ}
    (hb : b ∈ partners) (hDU : D ⊆ U) (hUCatalog : ∀ p ∈ U, p ∈ farNinePrimeList)
    (hF : F ⊆ free b) (hqPos : 0 < q)
    (hq : q = 11 ^ j * (∏ p ∈ F, p) * (∏ p ∈ D, p))
    (hQCap : q ≤ 2506999201691867133929583811123664361881) :
    j ≤ 37 ∧
      ((q = 11 ^ j * (∏ p ∈ F, p) ∧
          (∏ p ∈ F, p) ≤ 2506999201691867133929583811123664361881 ∧ F.card ≤ 4) ∨
        ∃ d ∈ farNinePrimeList, ∃ A ∈ farTwoFreeMultiplierList,
          q = 11 ^ j * (A * d) ∧ A * d ≤ 2506999201691867133929583811123664361881 ∧
            j ≤ 18) := by
  let A := ∏ p ∈ F, p
  let B := ∏ p ∈ D, p
  have hEq : q = (11 : ℕ) ^ j * A * B := hq
  have hPos : 0 < (11 : ℕ) ^ j * A * B := hEq ▸ hqPos
  have hAOne : 1 ≤ A := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hPos)
  have hBOne : 1 ≤ B := Nat.pos_of_mul_pos_left hPos
  have hElevenOne : 1 ≤ (11 : ℕ) ^ j := Nat.pow_pos (by decide)
  have hProduct {J M E : ℕ} (hJ : J ≤ (11 : ℕ) ^ j) (hM : M ≤ A) (hE : E ≤ B) :
      J * M * E ≤ q := by
    rw [hEq]
    exact Nat.mul_le_mul (Nat.mul_le_mul hJ hM) hE
  have hALower : (907039141 : ℕ) ^ F.card ≤ A := by
    change (907039141 : ℕ) ^ F.card ≤ ∏ p ∈ F, p
    rw [← Finset.prod_const (s := F)]
    exact Finset.prod_le_prod' fun p hp => free_lower b hb p (hF hp)
  have hDFloor (d : ℕ) (hd : d ∈ D) : 58922351164924629223 ≤ d :=
    far_nine_prime_list_floor (hUCatalog d (hDU hd))
  have hBLower : (58922351164924629223 : ℕ) ^ D.card ≤ B := by
    change (58922351164924629223 : ℕ) ^ D.card ≤ ∏ p ∈ D, p
    rw [← Finset.prod_const (s := D)]
    exact Finset.prod_le_prod' hDFloor
  have hj : j ≤ 37 := by
    by_contra! hLarge
    have hPow : (11 : ℕ) ^ 38 ≤ 11 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have hLower : (11 : ℕ) ^ 38 ≤ q := by
      simpa only [Nat.mul_one] using hProduct hPow hAOne hBOne
    exact (by decide +kernel : 2506999201691867133929583811123664361881 < (11 : ℕ) ^ 38).not_ge
      (hLower.trans hQCap)
  have hDCard : D.card ≤ 1 := by
    by_contra! hMany
    have hFloor : (58922351164924629223 : ℕ) ^ 2 ≤ B :=
      (Nat.pow_le_pow_right (by decide) (by omega)).trans hBLower
    have hLower : (58922351164924629223 : ℕ) ^ 2 ≤ q := by
      simpa only [Nat.one_mul] using hProduct hElevenOne hAOne hFloor
    exact (by decide +kernel :
      2506999201691867133929583811123664361881 < (58922351164924629223 : ℕ) ^ 2).not_ge
      (hLower.trans hQCap)
  refine ⟨hj, ?_⟩
  rcases (show D.card = 0 ∨ D.card = 1 by omega) with hEmpty | hSingleton
  · have hB : B = 1 := by
      simp only [B, Finset.card_eq_zero.mp hEmpty, Finset.prod_empty]
    have hALe : A ≤ q := by
      simpa only [Nat.one_mul, Nat.mul_one] using hProduct hElevenOne (le_refl A) hBOne
    have hFCard : F.card ≤ 4 := by
      by_contra! hMany
      have hLower : (907039141 : ℕ) ^ 5 ≤ q :=
        ((Nat.pow_le_pow_right (by decide) (by omega)).trans hALower).trans hALe
      exact (by decide +kernel :
        2506999201691867133929583811123664361881 < (907039141 : ℕ) ^ 5).not_ge
        (hLower.trans hQCap)
    exact Or.inl ⟨by simpa only [hB, Nat.mul_one] using hEq, hALe.trans hQCap, hFCard⟩
  · obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hSingleton
    have hdD : d ∈ D := hd.symm ▸ Finset.mem_singleton_self d
    have hB : B = d := by simp only [B, hd, Finset.prod_singleton]
    have hFloor : 58922351164924629223 ≤ B := hB.symm ▸ hDFloor d hdD
    have hFCard : F.card ≤ 2 := by
      by_contra! hMany
      have hAPow : (907039141 : ℕ) ^ 3 ≤ A :=
        (Nat.pow_le_pow_right (by decide) (by omega)).trans hALower
      have hLower : (907039141 : ℕ) ^ 3 * 58922351164924629223 ≤ q := by
        simpa only [Nat.one_mul] using hProduct hElevenOne hAPow hFloor
      exact (by decide +kernel :
        2506999201691867133929583811123664361881 <
          (907039141 : ℕ) ^ 3 * 58922351164924629223).not_ge (hLower.trans hQCap)
    have hjSmall : j ≤ 18 := by
      by_contra! hLarge
      have hPow : (11 : ℕ) ^ 19 ≤ 11 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      have hLower : (11 : ℕ) ^ 19 * 58922351164924629223 ≤ q := by
        simpa only [Nat.mul_one] using hProduct hPow hAOne hFloor
      exact (by decide +kernel :
        2506999201691867133929583811123664361881 <
          (11 : ℕ) ^ 19 * 58922351164924629223).not_ge (hLower.trans hQCap)
    have hABLe : A * B ≤ q := by
      simpa only [Nat.one_mul] using hProduct hElevenOne (le_refl A) (le_refl B)
    refine Or.inr ⟨d, hUCatalog d (hDU hdD), A, far_two_free_multiplier_mem hb hF hFCard,
      ?_, ?_, hjSmall⟩
    · rw [hEq, hB, Nat.mul_assoc]
    · simpa only [hB] using hABLe.trans hQCap

#print axioms far_terminal_window_shapes_4018

end OMA.Erdos1052Z11FarTerminalWindowShapes4018
