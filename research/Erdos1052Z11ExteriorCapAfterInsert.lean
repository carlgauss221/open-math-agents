import Erdos1052Z11ExteriorAbundance
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorCapAfterInsert

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B)
open OMA.Erdos1052Z11ExteriorAbundance (least_exterior_lt)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta)
open private W B from Erdos1052Z11Without240283

/-- Bound the next least exterior prime using a lower bound on the newly inserted prime. -/
theorem least_exterior_after_insert_lt {m e m₀ e₀ lo p k L J : ℕ} {P C : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hC : C ⊆ P) (hp : p ∈ P) (hpOut : p ∉ C) (hLo : 0 < lo) (hFloor : lo ≤ p)
    (hCard : (availableCoreFactors C).card + 1 ≤ k)
    (hm : m₀ ≤ m) (he : e₀ ≤ e) (hL : 3 ≤ L) (hDelta : tailDelta L J < 1)
    (hCap : seedRatio m₀ e₀ * (∏ q ∈ C, W q) * W lo *
      (B L ^ k * (1 / (1 - tailDelta L J))) < 2) :
    ∃ q ∈ P \ insert p C, q < L ∧ (∀ r ∈ P \ insert p C, q ≤ r) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ q + 1 → r ∈ insert p C) := by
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
  have hTail : (0 : ℚ) ≤ 1 / (1 - tailDelta L J) := div_nonneg (by norm_num) (sub_nonneg.mpr hDelta.le)
  have hCoreProd : 0 ≤ ∏ q ∈ C, W q := Finset.prod_nonneg fun q _ => by unfold W; positivity
  have hPrefix : 0 ≤ seedRatio m₀ e₀ * ∏ q ∈ C, W q :=
    mul_nonneg (seedRatio_nonneg _ _) hCoreProd
  have hTailProd : 0 ≤ B L ^ (availableCoreFactors (insert p C)).card * (1 / (1 - tailDelta L J)) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hBase) _) hTail
  apply least_exterior_lt hP E (Finset.insert_subset hp hC) hm he hL hDelta
  refine lt_of_le_of_lt ?_ hCap
  calc
    _ = seedRatio m₀ e₀ * (∏ q ∈ C, W q) * W p *
        (B L ^ (availableCoreFactors (insert p C)).card * (1 / (1 - tailDelta L J))) := by
      rw [Finset.prod_insert hpOut]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hWeight hPrefix)
      (mul_le_mul_of_nonneg_right hPower hTail) hTailProd
      (mul_nonneg hPrefix (by unfold W; positivity))

end OMA.Erdos1052Z11ExteriorCapAfterInsert
