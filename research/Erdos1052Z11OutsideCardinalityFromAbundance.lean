import Erdos1052Z11ExteriorSeedBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11OutsideCardinalityFromAbundance

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_le seedRatio_nonneg abundance_eq_of_balance)
open private W weight_one from Erdos1052Z11Without240283

/-- If the abundance from at most `k` exterior primes is insufficient,
the exterior set has more than `k` elements. -/
theorem card_gt_of_abundance_cap {m e m₀ e₀ L k : ℕ} {P C : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hCore : C ⊆ P) (hm : m₀ ≤ m) (he : e₀ ≤ e) (hL : 0 < L)
    (hLow : ∀ p ∈ P \ C, L ≤ p)
    (hCap : seedRatio m₀ e₀ * (∏ r ∈ C, W r) * W L ^ k < 2) :
    k < (P \ C).card := by
  by_contra! hCard
  have hWeight (p : ℕ) (hp : p ∈ P \ C) : W p ≤ W L := by
    have hLQ : (0 : ℚ) < L := by exact_mod_cast hL
    have hpQ : (L : ℚ) ≤ p := by exact_mod_cast hLow p hp
    unfold W
    exact add_le_add_right (one_div_le_one_div_of_le hLQ hpQ) 1
  have hNonneg (p : ℕ) : 0 ≤ W p := zero_le_one.trans (weight_one p)
  have hOutside : (∏ p ∈ P \ C, W p) ≤ W L ^ k := calc
    _ ≤ ∏ _p ∈ P \ C, W L := Finset.prod_le_prod (fun p _ => hNonneg p) hWeight
    _ = W L ^ (P \ C).card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ (weight_one L) hCard
  have hCorePos : 0 ≤ ∏ p ∈ C, W p := Finset.prod_nonneg fun p _ => hNonneg p
  have hOutsidePos : 0 ≤ ∏ p ∈ P \ C, W p := Finset.prod_nonneg fun p _ => hNonneg p
  have hBalance := abundance_eq_of_balance hP E
  rw [← Finset.prod_sdiff (f := W) hCore] at hBalance
  have hUpper : (2 : ℚ) ≤ seedRatio m₀ e₀ * (∏ p ∈ C, W p) * W L ^ k := calc
    2 = seedRatio m e * (∏ p ∈ C, W p) * (∏ p ∈ P \ C, W p) := by
      rw [← hBalance]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) hCorePos)
      hOutside hOutsidePos (mul_nonneg (seedRatio_nonneg _ _) hCorePos)
  exact (not_lt_of_ge hUpper) hCap

end OMA.Erdos1052Z11OutsideCardinalityFromAbundance
