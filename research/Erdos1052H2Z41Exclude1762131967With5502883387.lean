import Erdos1052H2Z41SupplierBoundsAfter7414796863

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_nonneg two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 kk_le)
open private ratio from Erdos1052H2Z41With26407Cap
open private pure_prime_large ratio_one_le ratio_le_of_le from Erdos1052H2Z41LimitSharedSource
open private even_supplier_multiplier from Erdos1052H2Z41LeafSources

open private caseCore unassignedBase available minimum minimum_pos
  from Erdos1052H2Z41SmallSource550Forks


open private weightedProduct from Erdos1052H2Z41Exclude11005766773After1762131967

private def strengthenedMinimum (C : Finset ℕ) (q : ℕ) : ℕ :=
  if q = 166783 then 2 * 166783 * 1048576 - 1
  else if q = 2096893 then
    if 45979404571 ∈ C then 2 * 2096893 * 1048576 - 1 else 2 * 2096893 * 131072 - 1
  else if q = 1762131967 then 2 * 1762131967 * 256 - 1
  else if q = 7414796863 then 2 * 7414796863 * 1024 - 1
  else if q = 26407 then 2 * 26407 * 16777216 - 1
  else if q = 45979404571 then 2 * 45979404571 * 1024 - 1
  else if q = 55379492863 then 2 * 55379492863 * 1024 - 1
  else if q = 5502883387 then 176092268383
  else minimum q

private theorem strengthened_pos (C : Finset ℕ) (q : ℕ) : 1 < strengthenedMinimum C q := by
  unfold strengthenedMinimum
  split
  · decide
  split
  · split <;> decide
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split
  · decide
  · exact minimum_pos q

private def numerator741 (C : Finset ℕ) : ℕ :=
  (2 ^ 61 + 1) * (1 + 41 ^ 32) * (10 ^ 13 + 31) *
    (∏ p ∈ caseCore C, (p + 1)) * ∏ q ∈ available C, (strengthenedMinimum C q + 1)

private def denominator741 (C : Finset ℕ) : ℕ :=
  2 ^ 61 * 41 ^ 32 * 10 ^ 13 *
    (∏ p ∈ caseCore C, p) * ∏ q ∈ available C, (strengthenedMinimum C q - 1)

private def optionalPrimes : Finset ℕ := {45979404571, 55379492863}
private def with741 (D : Finset ℕ) : Finset ℕ := insert 7414796863 (insert 1762131967 D)

set_option maxHeartbeats 2200000 in
private theorem checked_cap741 :
    ∀ D ∈ optionalPrimes.powerset, numerator741 (with741 D) <
      2 * denominator741 (with741 D) := by decide

set_option maxHeartbeats 2200000 in
private theorem numeric_cap741 {C : Finset ℕ} (hn : numerator741 C < 2 * denominator741 C) (hcorePos : ∀ p ∈ caseCore C, 0 < p) :
    (1 + 1 / (2 : ℚ) ^ 61) *
      (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (∏ p ∈ caseCore C, (1 + 1 / (p : ℚ))) *
      (weightedProduct C (strengthenedMinimum C) * (1 + 31 / (10 : ℚ) ^ 13)) < 2 := by
  have hcPos : 0 < ∏ p ∈ caseCore C, p := Finset.prod_pos hcorePos
  have hsPos : 0 < ∏ q ∈ available C, (strengthenedMinimum C q - 1) :=
    Finset.prod_pos fun q _ => Nat.sub_pos_of_lt (strengthened_pos C q)
  have hdPos : 0 < denominator741 C := by
    unfold denominator741
    exact Nat.mul_pos (Nat.mul_pos (by decide) hcPos) hsPos
  have hR : (numerator741 C : ℚ) / denominator741 C < 2 :=
    (div_lt_iff₀ (by exact_mod_cast hdPos)).mpr (by exact_mod_cast hn)
  have hCP : (∏ p ∈ caseCore C, (1 + 1 / (p : ℚ))) =
      ((∏ p ∈ caseCore C, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ caseCore C, p : ℕ) : ℚ) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    push_cast
    have hp' : (0 : ℚ) < p := by exact_mod_cast hcorePos p hp
    field_simp
  have hSP : weightedProduct C (strengthenedMinimum C) =
      ((∏ q ∈ available C, (strengthenedMinimum C q + 1) : ℕ) : ℚ) /
        ((∏ q ∈ available C, (strengthenedMinimum C q - 1) : ℕ) : ℚ) := by
    unfold weightedProduct
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro q _hq
    unfold ratio
    rw [Nat.cast_add, Nat.cast_sub (Nat.one_le_of_lt (strengthened_pos C q)), Nat.cast_one]
  rw [hCP, hSP]
  unfold numerator741 denominator741 at hR
  push_cast at hR ⊢
  simp only [div_eq_mul_inv, mul_inv_rev] at hR ⊢
  convert hR using 1
  ring

/-- The branch with both 1762131967 and 7414796863 has no solution
to the divisor balance in the large fourth core. -/
theorem excludes_7414796863_after_1762131967 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith1762131967 ⊆ P) :
    7414796863 ∉ P := by
  classical
  intro h741
  let D := P.filter (fun p => p ∈ optionalPrimes)
  let C := with741 D
  have hBase : coreWith5502883387 ⊆ P := fun _ h => hCore (Finset.mem_insert_of_mem h)
  have hD : D ⊆ optionalPrimes := fun _ hp => (Finset.mem_filter.mp hp).2
  have hC : C ⊆ P := Finset.insert_subset h741
    (Finset.insert_subset (hCore (by decide)) (Finset.filter_subset _ _))
  have hS : caseCore C ⊆ P := Finset.union_subset hBase hC
  have hC41 : 41 ∉ C := by
    intro h
    simp only [C, with741, Finset.mem_insert] at h
    rcases h with h | h | h
    · exact (by decide : (41 : ℕ) ≠ 7414796863) h
    · exact (by decide : (41 : ℕ) ≠ 1762131967) h
    · exact (by decide : (41 : ℕ) ∉ optionalPrimes) (hD h)
  have hn275 : 2751458011 ∉ P := by
    intro h
    exact (by decide : ¬ 5084654311 ≤ 2751458011)
      (simple_prime_cutoff_after_1762131967 hP E hCore h (by decide))
  have hStart : coreWith1762131967 ⊆ caseCore C := Finset.insert_subset
    (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    Finset.subset_union_left
  have hLarge : ∀ p ∈ P, p ∉ caseCore C → 60000000000 ≤ p := by
    intro p hp hOut
    by_contra! hsmall
    have hs := simple_prime_cases_after_1762131967 hP E hm4 he hCore hp
      (fun h => hOut (hStart h)) hsmall
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    have hpC : p ∈ C := by
      rcases hs with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact (excludes_11005766773_after_1762131967 hP E hm4 he hCore hp).elim
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hp, by decide⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hp, by decide⟩))
    exact hOut (Finset.mem_union_right _ hpC)
  have hCore741 : coreWith7414796863 ⊆ P := Finset.insert_subset h741 hCore
  have hOldCore : coreWith131071 ⊆ P :=
    (by decide : coreWith131071 ⊆ coreWith5502883387).trans hBase
  have hBound (p : ℕ) (hp : p ∈ P) (_hout : p ∉ caseCore C) (hlo : 60000000000 ≤ p)
      (q : ℕ) (hq : q ∈ available C) (hd : q ∣ p + 1) : strengthenedMinimum C q ≤ p := by
    have hqP : q ∈ P := by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp hq).1 with h | h
      · exact hBase ((by decide : unassignedBase ⊆ coreWith5502883387) h)
      · exact hC h
    unfold strengthenedMinimum
    split
    · rename_i hEq
      apply supplier_lower_bound_after_7414796863 0 hP E hm4 hCore741
      · change 166783 ∈ P
        exact hEq ▸ hqP
      · exact fun h => ((by decide : (0 : Fin 8) ≠ 7) h).elim
      · exact hp
      · exact hlo
      · change 166783 ∣ p + 1
        exact hEq ▸ hd
    split
    · rename_i hEq
      split
      · rename_i h459
        apply supplier_lower_bound_after_7414796863 7 hP E hm4 hCore741
        · change 2096893 ∈ P
          exact hEq ▸ hqP
        · exact fun _ => hC h459
        · exact hp
        · exact hlo
        · change 2096893 ∣ p + 1
          exact hEq ▸ hd
      · apply supplier_lower_bound_after_7414796863 1 hP E hm4 hCore741
        · change 2096893 ∈ P
          exact hEq ▸ hqP
        · exact fun h => ((by decide : (1 : Fin 8) ≠ 7) h).elim
        · exact hp
        · exact hlo
        · change 2096893 ∣ p + 1
          exact hEq ▸ hd
    split
    · rename_i hEq
      apply supplier_lower_bound_after_7414796863 2 hP E hm4 hCore741
      · change 1762131967 ∈ P
        exact hEq ▸ hqP
      · exact fun h => ((by decide : (2 : Fin 8) ≠ 7) h).elim
      · exact hp
      · exact hlo
      · change 1762131967 ∣ p + 1
        exact hEq ▸ hd
    split
    · rename_i hEq
      apply supplier_lower_bound_after_7414796863 3 hP E hm4 hCore741
      · change 7414796863 ∈ P
        exact hEq ▸ hqP
      · exact fun h => ((by decide : (3 : Fin 8) ≠ 7) h).elim
      · exact hp
      · exact hlo
      · change 7414796863 ∣ p + 1
        exact hEq ▸ hd
    split
    · rename_i hEq
      apply supplier_lower_bound_after_7414796863 4 hP E hm4 hCore741
      · change 26407 ∈ P
        exact hEq ▸ hqP
      · exact fun h => ((by decide : (4 : Fin 8) ≠ 7) h).elim
      · exact hp
      · exact hlo
      · change 26407 ∣ p + 1
        exact hEq ▸ hd
    split
    · rename_i hEq
      apply supplier_lower_bound_after_7414796863 5 hP E hm4 hCore741
      · change 45979404571 ∈ P
        exact hEq ▸ hqP
      · exact fun h => ((by decide : (5 : Fin 8) ≠ 7) h).elim
      · exact hp
      · exact hlo
      · change 45979404571 ∣ p + 1
        exact hEq ▸ hd
    split
    · rename_i hEq
      apply supplier_lower_bound_after_7414796863 6 hP E hm4 hCore741
      · change 55379492863 ∈ P
        exact hEq ▸ hqP
      · exact fun h => ((by decide : (6 : Fin 8) ≠ 7) h).elim
      · exact hp
      · exact hlo
      · change 55379492863 ∣ p + 1
        exact hEq ▸ hd
    split
    · rename_i hEq
      rcases simple_source_choices_with_5502883387 hP E hm4 hBase hp (hEq ▸ hd) with h | h | h
      · omega
      · exact h.ge
      · exact (by decide : 176092268383 ≤ 290629283201017).trans h
    unfold minimum
    split
    · rename_i hEq
      rcases supplier_gap_16777183_with_1048447 hP E hm4 hOldCore
          (hBase (by decide)) hp (hEq ▸ hd) with h | ⟨h, _⟩ | h
      · exact (hn275 (h ▸ hp)).elim
      · exact h.ge
      · exact (by decide : 451104896503 ≤ 3609912911743).trans h
    · apply max_le hlo
      have hqOdd := (hP q hqP).1.eq_two_or_odd.resolve_left (hP q hqP).2
      have hqNd : ¬ 2 ∣ q := by omega
      obtain ⟨t, ht, heq⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 hqNd hd
      have hT := Nat.mul_le_mul_left (2 * q) (show 1 ≤ t by omega)
      rw [mul_one, ← heq] at hT
      omega
  have hupper := completed_core_balance_with_supplier_minima C (strengthenedMinimum C) (strengthened_pos C)
    hP E hm4 he hS hC41 hLarge hBound
  have hcap := numeric_cap741 (checked_cap741 D (Finset.mem_powerset.mpr hD))
    (fun p hp => (hP p (hS hp)).1.pos)
  exact (not_le_of_gt hcap) hupper

/-- In the fourth core with 5502883387, the 1762131967 option is impossible. -/
theorem excludes_1762131967_with_5502883387 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith5502883387 ⊆ P) :
    1762131967 ∉ P := by
  intro h176
  have h176Core : coreWith1762131967 ⊆ P := Finset.insert_subset h176 hCore
  exact excludes_7414796863_after_1762131967 hP E hm4 he h176Core
    (requires_7414796863_after_1762131967 hP E hm4 he h176Core)

/-- Exactly one of 2147483647 and 2751458011 occurs in the large
fourth core with the small source 5502883387. -/
theorem unique_2147483647_or_2751458011_with_5502883387 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith5502883387 ⊆ P) :
    ∃! p : ℕ, p ∈ P ∧ (p = 2147483647 ∨ p = 2751458011) := by
  obtain ⟨p, hp, huni⟩ := unique_first_three_with_5502883387 hP E hm4 he hCore
  have hp' : p = 2147483647 ∨ p = 2751458011 := by
    rcases hp.2 with h | h
    · exact (excludes_1762131967_with_5502883387 hP E hm4 he hCore (h ▸ hp.1)).elim
    · exact h
  exact ⟨p, ⟨hp.1, hp'⟩, fun q hq => huni q ⟨hq.1, Or.inr hq.2⟩⟩

end OMA.Erdos1052Z41With26407
