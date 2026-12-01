import Erdos1052Z11HighSmallExteriorCatalogKernel
import Erdos1052Z11FarTenthSuccessorShape
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTerminalHeavySupportShapesAt2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open OMA.Erdos1052Z11FarTenthSuccessorShape (far_nine_prime_list_floor)
open OMA.Erdos1052Z11HighSmallExteriorCatalog (highSmallExteriorCatalog)
open private free free_lower from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

theorem high_small_exterior_catalog_floor {p : ℕ} (hp : p ∈ highSmallExteriorCatalog) :
    299581489507062026525588062207 ≤ p := by
  have hChecked : (highSmallExteriorCatalog.all fun x =>
      decide (299581489507062026525588062207 ≤ x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hChecked p hp)

/-- Once a heavy exterior occurs, the other odd factors consist of at
most two free core primes or one earlier exterior prime. -/
theorem far_terminal_heavy_support_shapes_at_2362
    {b h j q : ℕ} {F D U R : Finset ℕ} (hb : b ∈ partners)
    (hF : F ⊆ free b) (hD : D ⊆ U ∪ R)
    (hU : ∀ u ∈ U, u ∈ farNinePrimeList)
    (hR : ∀ p ∈ R, p ∈ highSmallExteriorCatalog) (hh : h ∈ D ∩ R)
    (hq : q = 11 ^ j * (∏ p ∈ F, p) * (∏ p ∈ D, p))
    (hQCap : q ≤ 73743622687695456138006480672450173486484170086073067) :
    j ≤ 22 ∧ h ≤ q ∧
      ((∃ A ∈ farTwoFreeMultiplierList, q = 11 ^ j * (h * A)) ∨
        ∃ u ∈ farNinePrimeList, j ≤ 3 ∧ q = 11 ^ j * (h * u)) := by
  let E := D.erase h
  let A := ∏ p ∈ F, p
  let B := ∏ p ∈ E, p
  obtain ⟨hhD, hhR⟩ := Finset.mem_inter.mp hh
  have hhFloor := high_small_exterior_catalog_floor (hR h hhR)
  have hFloorD (p : ℕ) (hp : p ∈ D) : 58922351164924629223 ≤ p := by
    rcases Finset.mem_union.mp (hD hp) with hpU | hpR
    · exact far_nine_prime_list_floor (hU p hpU)
    · exact (by decide : 58922351164924629223 ≤ 299581489507062026525588062207).trans
        (high_small_exterior_catalog_floor (hR p hpR))
  have hDProduct : h * B = ∏ p ∈ D, p := Finset.mul_prod_erase D (fun p => p) hhD
  have hEq : q = 11 ^ j * A * (h * B) := by rw [hq, hDProduct]
  have hALower : (907039141 : ℕ) ^ F.card ≤ A := by
    change (907039141 : ℕ) ^ F.card ≤ ∏ p ∈ F, p
    rw [← Finset.prod_const (s := F)]
    exact Finset.prod_le_prod' fun p hp => free_lower b hb p (hF hp)
  have hBLower : (58922351164924629223 : ℕ) ^ E.card ≤ B := by
    change (58922351164924629223 : ℕ) ^ E.card ≤ ∏ p ∈ E, p
    rw [← Finset.prod_const (s := E)]
    exact Finset.prod_le_prod' fun p hp => hFloorD p (Finset.mem_of_mem_erase hp)
  have hAOne : 1 ≤ A :=
    Finset.prod_pos fun p hp => (by decide : 0 < 907039141).trans_le (free_lower b hb p (hF hp))
  have hBOne : 1 ≤ B :=
    Finset.prod_pos fun p hp => (by decide : 0 < 58922351164924629223).trans_le
      (hFloorD p (Finset.mem_of_mem_erase hp))
  have hElevenOne : 1 ≤ (11 : ℕ) ^ j := Nat.pow_pos (by decide)
  have hProduct {J C H D' : ℕ} (hJ : J ≤ (11 : ℕ) ^ j) (hC : C ≤ A)
      (hH : H ≤ h) (hD' : D' ≤ B) : J * C * (H * D') ≤ q := by
    rw [hEq]
    exact Nat.mul_le_mul (Nat.mul_le_mul hJ hC) (Nat.mul_le_mul hH hD')
  have hhLe : h ≤ q := by
    simpa only [Nat.one_mul, Nat.mul_one] using hProduct hElevenOne hAOne le_rfl hBOne
  have hj : j ≤ 22 := by
    by_contra! hjLarge
    have hPow : (11 : ℕ) ^ 23 ≤ 11 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have hLo : (11 : ℕ) ^ 23 * 299581489507062026525588062207 ≤ q := by
      simpa only [Nat.one_mul, Nat.mul_one] using hProduct hPow hAOne hhFloor hBOne
    exact (by decide +kernel :
      73743622687695456138006480672450173486484170086073067 <
        (11 : ℕ) ^ 23 * 299581489507062026525588062207).not_ge (hLo.trans hQCap)
  have hECard : E.card ≤ 1 := by
    by_contra! hMany
    have hBLo : (58922351164924629223 : ℕ) ^ 2 ≤ B :=
      (Nat.pow_le_pow_right (by decide) (show 2 ≤ E.card by omega)).trans hBLower
    have hLo : 299581489507062026525588062207 * (58922351164924629223 : ℕ) ^ 2 ≤ q := by
      simpa only [Nat.one_mul] using hProduct hElevenOne hAOne hhFloor hBLo
    exact (by decide +kernel :
      73743622687695456138006480672450173486484170086073067 <
        299581489507062026525588062207 * (58922351164924629223 : ℕ) ^ 2).not_ge (hLo.trans hQCap)
  refine ⟨hj, hhLe, ?_⟩
  by_cases hNone : E = ∅
  · have hFCard : F.card ≤ 2 := by
      by_contra! hMany
      have hALo : (907039141 : ℕ) ^ 3 ≤ A :=
        (Nat.pow_le_pow_right (by decide) (show 3 ≤ F.card by omega)).trans hALower
      have hLo : (907039141 : ℕ) ^ 3 * 299581489507062026525588062207 ≤ q := by
        simpa only [Nat.one_mul, Nat.mul_one] using hProduct hElevenOne hALo hhFloor hBOne
      exact (by decide +kernel :
        73743622687695456138006480672450173486484170086073067 <
          (907039141 : ℕ) ^ 3 * 299581489507062026525588062207).not_ge (hLo.trans hQCap)
    have hB : B = 1 := by simp only [B, hNone, Finset.prod_empty]
    refine Or.inl ⟨A, far_two_free_multiplier_mem hb hF hFCard, ?_⟩
    rw [hEq, hB, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm A h]
  · have hCard : E.card = 1 := le_antisymm hECard
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hNone))
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hCard
    have huD : u ∈ D := Finset.mem_of_mem_erase (show u ∈ E from hu.symm ▸ Finset.mem_singleton_self u)
    have huLo := hFloorD u huD
    have hB : B = u := by simp only [B, hu, Finset.prod_singleton]
    have huOut : u ∉ R := by
      intro huR
      have huHeavy := high_small_exterior_catalog_floor (hR u huR)
      have hBLo : 299581489507062026525588062207 ≤ B := hB.symm ▸ huHeavy
      have hLo : (299581489507062026525588062207 : ℕ) ^ 2 ≤ q := by
        simpa only [Nat.one_mul, pow_two] using hProduct hElevenOne hAOne hhFloor hBLo
      exact (by decide +kernel :
        73743622687695456138006480672450173486484170086073067 <
          (299581489507062026525588062207 : ℕ) ^ 2).not_ge (hLo.trans hQCap)
    have huU := (Finset.mem_union.mp (hD huD)).resolve_right huOut
    have hBLo : 58922351164924629223 ≤ B := hB.symm ▸ huLo
    have hFEmpty : F = ∅ := by
      by_contra hNonempty
      have hFPos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hNonempty)
      have hALo : 907039141 ≤ A := by
        simpa only [pow_one] using
          ((Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) (show 1 ≤ F.card from hFPos)).trans hALower)
      have hLo : 907039141 * (299581489507062026525588062207 * 58922351164924629223) ≤ q := by
        simpa only [Nat.one_mul] using hProduct hElevenOne hALo hhFloor hBLo
      exact (by decide +kernel :
        73743622687695456138006480672450173486484170086073067 <
          907039141 * (299581489507062026525588062207 * 58922351164924629223)).not_ge (hLo.trans hQCap)
    have hjSmall : j ≤ 3 := by
      by_contra! hjLarge
      have hPow : (11 : ℕ) ^ 4 ≤ 11 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      have hLo : (11 : ℕ) ^ 4 * (299581489507062026525588062207 * 58922351164924629223) ≤ q := by
        simpa only [Nat.mul_one] using hProduct hPow hAOne hhFloor hBLo
      exact (by decide +kernel :
        73743622687695456138006480672450173486484170086073067 <
          (11 : ℕ) ^ 4 * (299581489507062026525588062207 * 58922351164924629223)).not_ge (hLo.trans hQCap)
    have hA : A = 1 := by simp only [A, hFEmpty, Finset.prod_empty]
    exact Or.inr ⟨u, hU u huU, hjSmall, by rw [hEq, hA, Nat.mul_one, hB]⟩

#print axioms high_small_exterior_catalog_floor
#print axioms far_terminal_heavy_support_shapes_at_2362

end OMA.Erdos1052Z11FarTerminalHeavySupportShapesAt2362
