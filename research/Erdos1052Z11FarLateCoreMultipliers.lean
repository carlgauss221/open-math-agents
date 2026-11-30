import Erdos1052Z11FarLateMultiplierData
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finset.Powerset

namespace OMA.Erdos1052Z11FarLateCoreMultipliers

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarLateMultiplierData (farLateCoreMultiplierList)
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

theorem far_late_core_multiplier_counts :
    (farLateCoreMultiplierList 57541523965341613).toFinset.card = 112 ∧
      (farLateCoreMultiplierList 57541523968855453).toFinset.card = 120 := by
  decide +kernel

/-- Only the least free factor is small enough for the mixed successor case. -/
theorem far_late_small_free_eq_907039141 {b f : ℕ} (hb : b ∈ partners)
    (hf : f ∈ free b) (hHi : f < 2147477503) : f = 907039141 := by
  have hCheck : ∀ b ∈ partners, ∀ f ∈ free b, f < 2147477503 → f = 907039141 := by
    decide +kernel
  exact hCheck b hb f hf hHi

private theorem core_products_checked :
    ∀ b ∈ partners, ∀ k ∈ Finset.range 4, ∀ F ∈ (free b).powersetCard k,
      2 * (∏ d ∈ F, d) ≤ 18 * 10 ^ 28 →
        (∏ d ∈ F, d) ∈ farLateCoreMultiplierList b := by
  decide +kernel

/-- Any product of free core factors below half the ninth cutoff occurs in the list. -/
theorem far_late_core_multiplier_mem {b : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hF : F ⊆ free b)
    (hBound : 2 * (∏ d ∈ F, d) ≤ 18 * 10 ^ 28) :
    (∏ d ∈ F, d) ∈ farLateCoreMultiplierList b := by
  have hProduct : 907039141 ^ F.card ≤ ∏ d ∈ F, d := by
    rw [← Finset.prod_const (s := F)]
    exact Finset.prod_le_prod' fun d hd => free_lower b hb d (hF hd)
  have hCard : F.card ≤ 3 := by
    by_contra! h
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) (show 4 ≤ F.card from h)
    have hTwice := Nat.mul_le_mul_left 2 (hPow.trans hProduct)
    exact (by decide : ¬ 2 * 907039141 ^ 4 ≤ 18 * 10 ^ 28) (hTwice.trans hBound)
  exact core_products_checked b hb F.card (Finset.mem_range.mpr (Nat.lt_succ_of_le hCard))
    F (Finset.mem_powersetCard.mpr ⟨hF, rfl⟩) hBound

end OMA.Erdos1052Z11FarLateCoreMultipliers
