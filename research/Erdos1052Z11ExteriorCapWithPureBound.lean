import Erdos1052Z11ExteriorAbundanceWithPureBound
import Erdos1052Z11ExteriorSeedBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorCapWithPureBound

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B)
open OMA.Erdos1052Z11ExteriorAbundanceWithPureBound (exterior_prod_le_with_pure_bound)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg seedRatio_le abundance_eq_of_balance)
open private W B from Erdos1052Z11Without240283

/-- A strict abundance cap with a supplied estimate for pure roots forces an exterior prime. -/
theorem exists_exterior_lt_of_pure_cap {m e m₀ e₀ L : ℕ} {P C : Finset ℕ} {U : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hCore : C ⊆ P) (hm : m₀ ≤ m) (he : e₀ ≤ e) (hL : 3 ≤ L)
    (hPure : ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime ∧ L ≤ p) →
      (∀ p ∈ R, ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) → (∏ p ∈ R, B p) ≤ U)
    (hCap : seedRatio m₀ e₀ * (∏ p ∈ C, W p) * (B L ^ (availableCoreFactors C).card * U) < 2) :
    ∃ p ∈ P \ C, p < L := by
  by_contra! hLow
  have hOutside := exterior_prod_le_with_pure_bound hP E hCore hL hLow hPure
  have hPos (S : Finset ℕ) : 0 ≤ ∏ p ∈ S, W p :=
    Finset.prod_nonneg fun p _ => by unfold W; positivity
  have hSplit := Finset.prod_sdiff (f := W) hCore
  have hBalance := abundance_eq_of_balance hP E
  have hIdent : (2 : ℚ) = seedRatio m e * (∏ p ∈ C, W p) * (∏ p ∈ P \ C, W p) := by
    rw [← hSplit] at hBalance
    rw [← hBalance]
    ring
  have hUpper : (2 : ℚ) ≤ seedRatio m₀ e₀ * (∏ p ∈ C, W p) *
      (B L ^ (availableCoreFactors C).card * U) := by
    rw [hIdent]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) (hPos C))
      hOutside (hPos _) (mul_nonneg (seedRatio_nonneg _ _) (hPos C))
  exact (not_lt_of_ge hUpper) hCap

/-- Bound the next exterior prime using only a lower bound for the inserted prime
and an upper bound on the number of available factors. -/
theorem exists_exterior_after_insert_lt_of_pure_cap {m e m₀ e₀ lo p k L : ℕ}
    {P C : Finset ℕ} {U : ℚ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hCore : C ⊆ P) (hpP : p ∈ P) (hpOut : p ∉ C) (hLo : 0 < lo) (hFloor : lo ≤ p)
    (hCard : (availableCoreFactors C).card + 1 ≤ k)
    (hm : m₀ ≤ m) (he : e₀ ≤ e) (hL : 3 ≤ L)
    (hPure : ∀ R : Finset ℕ, (∀ q ∈ R, q.Prime ∧ L ≤ q) →
      (∀ q ∈ R, ∃ a j : ℕ, q + 1 = 2 ^ a * 11 ^ j) → (∏ q ∈ R, B q) ≤ U)
    (hCap : seedRatio m₀ e₀ * (∏ q ∈ C, W q) * W lo * (B L ^ k * U) < 2) :
    ∃ q ∈ P \ insert p C, q < L := by
  have hAvailable : availableCoreFactors (insert p C) ⊆ insert p (availableCoreFactors C) := by
    intro q hq
    obtain ⟨hqInsert, hNoSource⟩ := Finset.mem_filter.mp hq
    rcases Finset.mem_insert.mp hqInsert with rfl | hqC
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hqC,
        fun r hr => hNoSource r (Finset.mem_insert_of_mem hr)⟩)
  have hNewCard : (availableCoreFactors (insert p C)).card ≤ k :=
    (Finset.card_le_card hAvailable).trans ((Finset.card_insert_le _ _).trans hCard)
  have hWeight : W p ≤ W lo := by
    unfold W
    have hLoQ : (0 : ℚ) < lo := by exact_mod_cast hLo
    have hFloorQ : (lo : ℚ) ≤ p := by exact_mod_cast hFloor
    exact add_le_add_right (one_div_le_one_div_of_le hLoQ hFloorQ) 1
  have hBase : (1 : ℚ) ≤ B L :=
    (show (1 : ℚ) ≤ 1 + 1 / (L : ℚ) from le_add_of_nonneg_right (by positivity)).trans
      (one_add_le_B (show 2 ≤ L by omega))
  have hPower := pow_le_pow_right₀ hBase hNewCard
  have hTail : 0 ≤ U := by
    have hOne : 1 ≤ U := by simpa using hPure ∅ (by simp) (by simp)
    exact zero_le_one.trans hOne
  have hCoreProd : 0 ≤ ∏ q ∈ C, W q := Finset.prod_nonneg fun q _ => by unfold W; positivity
  have hPrefix : 0 ≤ seedRatio m₀ e₀ * ∏ q ∈ C, W q :=
    mul_nonneg (seedRatio_nonneg _ _) hCoreProd
  have hTailProd : 0 ≤ B L ^ (availableCoreFactors (insert p C)).card * U :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hBase) _) hTail
  apply exists_exterior_lt_of_pure_cap hP E (Finset.insert_subset hpP hCore) hm he hL hPure
  refine lt_of_le_of_lt ?_ hCap
  calc
    _ = seedRatio m₀ e₀ * (∏ q ∈ C, W q) * W p *
        (B L ^ (availableCoreFactors (insert p C)).card * U) := by
      rw [Finset.prod_insert hpOut]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hWeight hPrefix)
      (mul_le_mul_of_nonneg_right hPower hTail) hTailProd
      (mul_nonneg hPrefix (by unfold W; positivity))

end OMA.Erdos1052Z11ExteriorCapWithPureBound
