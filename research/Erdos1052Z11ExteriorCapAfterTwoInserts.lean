import Erdos1052Z11ExteriorCapWithPureBound
import Erdos1052Z11DivisorsAfterSmall1289301463Source
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorCapAfterTwoInserts

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_nonneg)
open OMA.Erdos1052Z11ExteriorCapWithPureBound (exists_exterior_after_insert_lt_of_pure_cap)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open private W B weight_one from Erdos1052Z11Without240283
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source

/-- A strict abundance cap with two inserted primes bounds the next least exterior prime
and places its odd successor factors other than 11 in the augmented core. -/
theorem least_exterior_after_two_insert_lt_of_pure_cap {m e m₀ e₀ lp lq p q k L : ℕ}
    {P C : Finset ℕ} {U : ℚ}
    (hP : ∀ s ∈ P, s.Prime ∧ s ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ s ∈ P, (s + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ s ∈ P, s)
    (hCore : C ⊆ P) (hpP : p ∈ P) (hpOut : p ∉ C)
    (hqP : q ∈ P) (hqOut : q ∉ insert p C)
    (hlp : 0 < lp) (hpFloor : lp ≤ p) (hlq : 0 < lq) (hqFloor : lq ≤ q)
    (hCard : (availableCoreFactors C).card + 2 ≤ k)
    (hm : m₀ ≤ m) (he : e₀ ≤ e) (hL : 3 ≤ L)
    (hPure : ∀ R : Finset ℕ, (∀ r ∈ R, r.Prime ∧ L ≤ r) →
      (∀ r ∈ R, ∃ a j : ℕ, r + 1 = 2 ^ a * 11 ^ j) → (∏ r ∈ R, B r) ≤ U)
    (hCap : seedRatio m₀ e₀ * (∏ r ∈ C, W r) * W lp * W lq * (B L ^ k * U) < 2) :
    ∃ r ∈ P \ insert q (insert p C), r < L ∧
      (∀ s ∈ P \ insert q (insert p C), r ≤ s) ∧
      (∀ s : ℕ, s.Prime → s ≠ 2 → s ≠ 11 → s ∣ r + 1 → s ∈ insert q (insert p C)) := by
  have hAvailable : availableCoreFactors (insert p C) ⊆ insert p (availableCoreFactors C) := by
    intro s hs
    obtain ⟨hsInsert, hNoSource⟩ := Finset.mem_filter.mp hs
    rcases Finset.mem_insert.mp hsInsert with rfl | hsCore
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hsCore,
        fun t ht => hNoSource t (Finset.mem_insert_of_mem ht)⟩)
  have hNewCard := (Finset.card_le_card hAvailable).trans (Finset.card_insert_le _ _)
  have hCard' : (availableCoreFactors (insert p C)).card + 1 ≤ k := by omega
  have hWeight : W p ≤ W lp := by
    unfold W
    have hlpQ : (0 : ℚ) < lp := by exact_mod_cast hlp
    have hpFloorQ : (lp : ℚ) ≤ p := by exact_mod_cast hpFloor
    exact add_le_add_right (one_div_le_one_div_of_le hlpQ hpFloorQ) 1
  have hNonneg (r : ℕ) : 0 ≤ W r := zero_le_one.trans (weight_one r)
  have hPrefix : 0 ≤ seedRatio m₀ e₀ * ∏ r ∈ C, W r :=
    mul_nonneg (seedRatio_nonneg _ _) (Finset.prod_nonneg fun r _ => hNonneg r)
  have hPureOne : 1 ≤ U := by simpa using hPure ∅ (by simp) (by simp)
  have hTailNonneg : 0 ≤ B L ^ k * U :=
    mul_nonneg (pow_nonneg (B_nonneg ((by decide : 1 ≤ 3).trans hL)) _) (zero_le_one.trans hPureOne)
  have hCap' : seedRatio m₀ e₀ * (∏ r ∈ insert p C, W r) * W lq * (B L ^ k * U) < 2 := by
    refine lt_of_le_of_lt ?_ hCap
    calc
      _ = seedRatio m₀ e₀ * (∏ r ∈ C, W r) * W p * W lq * (B L ^ k * U) := by
        rw [Finset.prod_insert hpOut]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWeight hPrefix) (hNonneg lq))
        hTailNonneg
  obtain ⟨x, hx, hxHi⟩ := exists_exterior_after_insert_lt_of_pure_cap hP E
    (Finset.insert_subset hpP hCore) hqP hqOut hlq hqFloor hCard' hm he hL hPure hCap'
  let D := P \ insert q (insert p C)
  have hD : D.Nonempty := ⟨x, hx⟩
  let r := D.min' hD
  have hr := D.min'_mem hD
  have hMin (s : ℕ) (hs : s ∈ D) : r ≤ s := D.min'_le s hs
  have hrP := (Finset.mem_sdiff.mp hr).1
  have hBound : r + 1 < 2 * r := by
    have hrTwo := (hP r hrP).1.two_le
    omega
  refine ⟨r, hr, (hMin x hx).trans_lt hxHi, hMin, ?_⟩
  exact factors_in_core_of_lt_twice_floor hP E
    (fun s hs hsOut => hMin s (Finset.mem_sdiff.mpr ⟨hs, hsOut⟩)) hrP hBound

end OMA.Erdos1052Z11ExteriorCapAfterTwoInserts
