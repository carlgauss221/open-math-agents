import Erdos1052Z11ExteriorCapWithPureBound
import Erdos1052Z11DivisorsAfterSmall1289301463Source
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorCapAfterFourInserts

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B)
open OMA.Erdos1052Z11ExteriorCapWithPureBound (exists_exterior_lt_of_pure_cap)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open private W B weight_one from Erdos1052Z11Without240283
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source

/-- An insertion can add at most one available factor. -/
theorem available_card_insert_le (C : Finset ℕ) (p : ℕ) :
    (availableCoreFactors (insert p C)).card ≤ (availableCoreFactors C).card + 1 := by
  have hSub : availableCoreFactors (insert p C) ⊆ insert p (availableCoreFactors C) := by
    intro q hq
    obtain ⟨hqInsert, hNoSource⟩ := Finset.mem_filter.mp hq
    rcases Finset.mem_insert.mp hqInsert with rfl | hqC
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hqC,
        fun r hr => hNoSource r (Finset.mem_insert_of_mem hr)⟩)
  exact (Finset.card_le_card hSub).trans (Finset.card_insert_le _ _)

/-- Four insertions increase the available-factor count by at most four. -/
theorem available_card_after_four_inserts_le (C : Finset ℕ) (p q r s : ℕ) :
    (availableCoreFactors (insert s (insert r (insert q (insert p C))))).card ≤
      (availableCoreFactors C).card + 4 := calc
  _ ≤ (availableCoreFactors (insert r (insert q (insert p C)))).card + 1 :=
    available_card_insert_le _ _
  _ ≤ (availableCoreFactors (insert q (insert p C))).card + 2 :=
    Nat.add_le_add_right (available_card_insert_le _ _) 1
  _ ≤ (availableCoreFactors (insert p C)).card + 3 :=
    Nat.add_le_add_right (available_card_insert_le _ _) 2
  _ ≤ _ := Nat.add_le_add_right (available_card_insert_le _ _) 3

/-- A strict cap using an upper bound on the available-factor count controls the least
exterior prime and the prime divisors of its successor apart from 2 and 11. -/
theorem least_exterior_lt_of_pure_cap {m e m₀ e₀ k L : ℕ} {P C : Finset ℕ} {U : ℚ}
    (hP : ∀ t ∈ P, t.Prime ∧ t ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ t ∈ P, (t + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ t ∈ P, t)
    (hCore : C ⊆ P) (hCard : (availableCoreFactors C).card ≤ k)
    (hm : m₀ ≤ m) (he : e₀ ≤ e) (hL : 3 ≤ L)
    (hPure : ∀ R : Finset ℕ, (∀ x ∈ R, x.Prime ∧ L ≤ x) →
      (∀ x ∈ R, ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) → (∏ x ∈ R, B x) ≤ U)
    (hCap : seedRatio m₀ e₀ * (∏ x ∈ C, W x) * (B L ^ k * U) < 2) :
    ∃ t ∈ P \ C, t < L ∧ (∀ u ∈ P \ C, t ≤ u) ∧
      (∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 11 → u ∣ t + 1 → u ∈ C) := by
  have hBase : 1 ≤ B L := (weight_one L).trans (one_add_le_B ((by decide : 2 ≤ 3).trans hL))
  have hUOne : 1 ≤ U := by simpa using hPure ∅ (by simp) (by simp)
  have hPrefix : 0 ≤ seedRatio m₀ e₀ * ∏ x ∈ C, W x :=
    mul_nonneg (seedRatio_nonneg _ _) (Finset.prod_nonneg fun x _ => zero_le_one.trans (weight_one x))
  have hCap' : seedRatio m₀ e₀ * (∏ x ∈ C, W x) * (B L ^ (availableCoreFactors C).card * U) < 2 := by
    refine lt_of_le_of_lt ?_ hCap
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBase hCard) (zero_le_one.trans hUOne)) hPrefix
  obtain ⟨x, hx, hxHi⟩ := exists_exterior_lt_of_pure_cap hP E hCore hm he hL hPure hCap'
  let D := P \ C
  have hD : D.Nonempty := ⟨x, hx⟩
  let t := D.min' hD
  have ht := D.min'_mem hD
  have hMin (u : ℕ) (hu : u ∈ D) : t ≤ u := D.min'_le u hu
  have htP := (Finset.mem_sdiff.mp ht).1
  have hTwice : t + 1 < 2 * t := by
    simpa only [two_mul] using Nat.add_lt_add_left (hP t htP).1.one_lt t
  refine ⟨t, ht, (hMin x hx).trans_lt hxHi, hMin, ?_⟩
  exact factors_in_core_of_lt_twice_floor hP E
    (fun u hu huOut => hMin u (Finset.mem_sdiff.mpr ⟨hu, huOut⟩)) htP hTwice

/-- Apply the cap to the core obtained by inserting four primes. -/
theorem least_exterior_after_four_insert_lt_of_pure_cap {m e m₀ e₀ p q r s k L : ℕ}
    {P C : Finset ℕ} {U : ℚ}
    (hP : ∀ t ∈ P, t.Prime ∧ t ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ t ∈ P, (t + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ t ∈ P, t)
    (hCore : C ⊆ P) (hpP : p ∈ P) (hqP : q ∈ P) (hrP : r ∈ P) (hsP : s ∈ P)
    (hm : m₀ ≤ m) (he : e₀ ≤ e)
    (hCard : (availableCoreFactors C).card + 4 ≤ k) (hL : 3 ≤ L)
    (hPure : ∀ R : Finset ℕ, (∀ x ∈ R, x.Prime ∧ L ≤ x) →
      (∀ x ∈ R, ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) → (∏ x ∈ R, B x) ≤ U)
    (hCap : seedRatio m₀ e₀ * (∏ x ∈ insert s (insert r (insert q (insert p C))), W x) *
      (B L ^ k * U) < 2) :
    let D := insert s (insert r (insert q (insert p C)))
    ∃ t ∈ P \ D, t < L ∧ (∀ u ∈ P \ D, t ≤ u) ∧
      (∀ u : ℕ, u.Prime → u ≠ 2 → u ≠ 11 → u ∣ t + 1 → u ∈ D) := by
  have hD := Finset.insert_subset hsP
    (Finset.insert_subset hrP (Finset.insert_subset hqP (Finset.insert_subset hpP hCore)))
  exact least_exterior_lt_of_pure_cap hP E hD
    ((available_card_after_four_inserts_le C p q r s).trans hCard) hm he hL hPure hCap

end OMA.Erdos1052Z11ExteriorCapAfterFourInserts
