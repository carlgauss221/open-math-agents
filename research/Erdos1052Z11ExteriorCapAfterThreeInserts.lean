import Erdos1052Z11ExteriorCapAfterTwoInserts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorCapAfterThreeInserts

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_nonneg)
open OMA.Erdos1052Z11ExteriorCapAfterTwoInserts (least_exterior_after_two_insert_lt_of_pure_cap)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open private W B weight_one from Erdos1052Z11Without240283

/-- After inserting three primes, a strict abundance cap bounds the least remaining exterior prime
and places its odd successor factors other than 11 in the augmented core. -/
theorem least_exterior_after_three_insert_lt_of_pure_cap {m e m₀ e₀ lp lq lr p q r k L : ℕ}
    {P C : Finset ℕ} {U : ℚ}
    (hP : ∀ s ∈ P, s.Prime ∧ s ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ s ∈ P, (s + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ s ∈ P, s)
    (hCore : C ⊆ P) (hpP : p ∈ P) (hpOut : p ∉ C)
    (hqP : q ∈ P) (hqOut : q ∉ insert p C)
    (hrP : r ∈ P) (hrOut : r ∉ insert q (insert p C))
    (hlp : 0 < lp) (hpFloor : lp ≤ p) (hlq : 0 < lq) (hqFloor : lq ≤ q) (hlr : 0 < lr) (hrFloor : lr ≤ r)
    (hCard : (availableCoreFactors C).card + 3 ≤ k)
    (hm : m₀ ≤ m) (he : e₀ ≤ e) (hL : 3 ≤ L)
    (hPure : ∀ R : Finset ℕ, (∀ s ∈ R, s.Prime ∧ L ≤ s) →
      (∀ s ∈ R, ∃ a j : ℕ, s + 1 = 2 ^ a * 11 ^ j) → (∏ s ∈ R, B s) ≤ U)
    (hCap : seedRatio m₀ e₀ * (∏ s ∈ C, W s) * W lp * W lq * W lr * (B L ^ k * U) < 2) :
    ∃ s ∈ P \ insert r (insert q (insert p C)), s < L ∧
      (∀ t ∈ P \ insert r (insert q (insert p C)), s ≤ t) ∧
      (∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ s + 1 → t ∈ insert r (insert q (insert p C))) := by
  have hAvailable : availableCoreFactors (insert p C) ⊆ insert p (availableCoreFactors C) := by
    intro s hs
    obtain ⟨hsInsert, hNoSource⟩ := Finset.mem_filter.mp hs
    rcases Finset.mem_insert.mp hsInsert with rfl | hsCore
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hsCore,
        fun t ht => hNoSource t (Finset.mem_insert_of_mem ht)⟩)
  have hNewCard := (Finset.card_le_card hAvailable).trans (Finset.card_insert_le _ _)
  have hCard' : (availableCoreFactors (insert p C)).card + 2 ≤ k := by omega
  have hWeight : W p ≤ W lp := by
    unfold W
    have hlpQ : (0 : ℚ) < lp := by exact_mod_cast hlp
    have hpFloorQ : (lp : ℚ) ≤ p := by exact_mod_cast hpFloor
    exact add_le_add_right (one_div_le_one_div_of_le hlpQ hpFloorQ) 1
  have hNonneg (s : ℕ) : 0 ≤ W s := zero_le_one.trans (weight_one s)
  have hPrefix : 0 ≤ seedRatio m₀ e₀ * ∏ s ∈ C, W s :=
    mul_nonneg (seedRatio_nonneg _ _) (Finset.prod_nonneg fun s _ => hNonneg s)
  have hPureOne : 1 ≤ U := by simpa using hPure ∅ (by simp) (by simp)
  have hTailNonneg : 0 ≤ B L ^ k * U :=
    mul_nonneg (pow_nonneg (B_nonneg ((by decide : 1 ≤ 3).trans hL)) _) (zero_le_one.trans hPureOne)
  have hCap' : seedRatio m₀ e₀ * (∏ s ∈ insert p C, W s) * W lq * W lr * (B L ^ k * U) < 2 := by
    refine lt_of_le_of_lt ?_ hCap
    calc
      _ = seedRatio m₀ e₀ * (∏ s ∈ C, W s) * W p * W lq * W lr * (B L ^ k * U) := by
        rw [Finset.prod_insert hpOut]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWeight hPrefix) (hNonneg lq))
          (hNonneg lr))
        hTailNonneg
  exact least_exterior_after_two_insert_lt_of_pure_cap hP E
    (Finset.insert_subset hpP hCore) hqP hqOut hrP hrOut hlq hqFloor hlr hrFloor hCard' hm he hL hPure hCap'

end OMA.Erdos1052Z11ExteriorCapAfterThreeInserts
