import Erdos1052H2Z41NextSourcesAfter2751458011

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

open private compatible source3361 source26407 from Erdos1052H2Z41SmallSource550Forks
open private prime_4434685951 from Erdos1052H2Z41After1762131967With5502883387

private def minimum275 (q : ℕ) : ℕ :=
  if q = 2751458011 then 22539944026111
  else if q = 5502883387 then 176092268383
  else if q = 7414796863 then 15185503975423
  else max 60000000000 (2 * q - 1)

private theorem minimum275_pos (q : ℕ) : 1 < minimum275 q := by
  unfold minimum275
  split <;> try decide
  split <;> try decide
  split
  · decide
  · exact (by decide : 1 < 60000000000).trans_le (le_max_left _ _)

private def numerator275 (C : Finset ℕ) : ℕ :=
  (2 ^ 61 + 1) * (1 + 41 ^ 32) * (10 ^ 13 + 31) *
    (∏ p ∈ caseCore C, (p + 1)) * ∏ q ∈ available C, (minimum275 q + 1)

private def denominator275 (C : Finset ℕ) : ℕ :=
  2 ^ 61 * 41 ^ 32 * 10 ^ 13 *
    (∏ p ∈ caseCore C, p) * ∏ q ∈ available C, (minimum275 q - 1)

private def optionalPrimes : Finset ℕ :=
  {14555644027, 14825182783, 28194111487, 45979404571, 55379492863}

private theorem covers_candidates :
    smallAdditionalPrimesWith5502883387 ⊆ optionalPrimes ∪
      ({1762131967, 2147483647, 2751458011, 4434685951, 7414796863, 35477487607, 11005766773} : Finset ℕ) := by
  decide

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 16384 in
private theorem checked_cap275 :
    ∀ D ∈ optionalPrimes.powerset, compatible D →
      numerator275 (insert 7414796863 (insert 2751458011 D)) <
        2 * denominator275 (insert 7414796863 (insert 2751458011 D)) := by decide

set_option maxHeartbeats 2200000 in
private theorem numeric_cap275 {C : Finset ℕ} (hn : numerator275 C < 2 * denominator275 C) (hcorePos : ∀ p ∈ caseCore C, 0 < p) :
    (1 + 1 / (2 : ℚ) ^ 61) *
      (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (∏ p ∈ caseCore C, (1 + 1 / (p : ℚ))) *
      (weightedProduct C minimum275 * (1 + 31 / (10 : ℚ) ^ 13)) < 2 := by
  have hcPos : 0 < ∏ p ∈ caseCore C, p := Finset.prod_pos hcorePos
  have hsPos : 0 < ∏ q ∈ available C, (minimum275 q - 1) :=
    Finset.prod_pos fun q _ => Nat.sub_pos_of_lt (minimum275_pos q)
  have hdPos : 0 < denominator275 C := by
    unfold denominator275
    exact Nat.mul_pos (Nat.mul_pos (by decide) hcPos) hsPos
  have hR : (numerator275 C : ℚ) / denominator275 C < 2 :=
    (div_lt_iff₀ (by exact_mod_cast hdPos)).mpr (by exact_mod_cast hn)
  have hCP : (∏ p ∈ caseCore C, (1 + 1 / (p : ℚ))) =
      ((∏ p ∈ caseCore C, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ caseCore C, p : ℕ) : ℚ) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    push_cast
    have hp' : (0 : ℚ) < p := by exact_mod_cast hcorePos p hp
    field_simp
  have hSP : weightedProduct C minimum275 =
      ((∏ q ∈ available C, (minimum275 q + 1) : ℕ) : ℚ) /
        ((∏ q ∈ available C, (minimum275 q - 1) : ℕ) : ℚ) := by
    unfold weightedProduct
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro q _hq
    unfold ratio
    rw [Nat.cast_add, Nat.cast_sub (Nat.one_le_of_lt (minimum275_pos q)), Nat.cast_one]
  rw [hCP, hSP]
  unfold numerator275 denominator275 at hR
  push_cast at hR ⊢
  simp only [div_eq_mul_inv, mul_inv_rev] at hR ⊢
  convert hR using 1
  ring

set_option maxHeartbeats 3500000 in
/-- With 7414796863 following 2751458011 and 4434685951 absent,
the small-prime balance forces 11005766773. -/
theorem requires_11005766773_after_7414796863_without_4434685951 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith7414796863After275 ⊆ P)
    (hNo443 : 4434685951 ∉ P) :
    11005766773 ∈ P := by
  classical
  by_contra hn
  have h275 : 2751458011 ∈ P := hCore (by decide)
  have h741 : 7414796863 ∈ P := hCore (by decide)
  have hBase : coreWith5502883387 ⊆ P :=
    (by decide : coreWith5502883387 ⊆ coreWith7414796863After275).trans hCore
  have hOut176 := excludes_1762131967_with_5502883387 hP E hm4 he hBase
  have hOut214 : 2147483647 ∉ P := by
    intro h214
    obtain ⟨_, _, huniq⟩ := unique_2147483647_or_2751458011_with_5502883387 hP E hm4 he hBase
    have hEq275 := huniq 2751458011 ⟨h275, Or.inr rfl⟩
    have hEq214 := huniq 2147483647 ⟨h214, Or.inl rfl⟩
    exact (by decide : (2147483647 : ℕ) ≠ 2751458011) (hEq214.trans hEq275.symm)
  let D := P.filter fun p => p ∈ optionalPrimes
  let C := insert 7414796863 (insert 2751458011 D)
  have hD : D ⊆ optionalPrimes := fun _ hp => (Finset.mem_filter.mp hp).2
  have hDP : D ⊆ P := Finset.filter_subset _ _
  have hC : C ⊆ P := Finset.insert_subset h741 (Finset.insert_subset h275 hDP)
  have hS : caseCore C ⊆ P := Finset.union_subset hBase hC
  have hC41 : 41 ∉ C := by
    intro h
    simp only [C, Finset.mem_insert] at h
    rcases h with h | h | h
    · exact (by decide : (41 : ℕ) ≠ 7414796863) h
    · exact (by decide : (41 : ℕ) ≠ 2751458011) h
    · exact (by decide : (41 : ℕ) ∉ optionalPrimes) (hD h)
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hCompat : compatible D := by
    refine ⟨Finset.card_le_one.mpr ?_, Finset.card_le_one.mpr ?_⟩
    · intro p hp q hq
      have hDvd : ∀ v ∈ source3361, 3361 ∣ v + 1 := by decide
      exact F3 3361 (hP 3361 (hBase (by decide))).1 (by decide) (by decide)
        p (hDP (Finset.mem_inter.mp hp).1) q (hDP (Finset.mem_inter.mp hq).1)
        (hDvd p (Finset.mem_inter.mp hp).2) (hDvd q (Finset.mem_inter.mp hq).2)
    · intro p hp q hq
      have hDvd : ∀ v ∈ source26407, 26407 ∣ v + 1 := by decide
      exact F3 26407 (hP 26407 (hBase (by decide))).1 (by decide) (by decide)
        p (hDP (Finset.mem_inter.mp hp).1) q (hDP (Finset.mem_inter.mp hq).1)
        (hDvd p (Finset.mem_inter.mp hp).2) (hDvd q (Finset.mem_inter.mp hq).2)
  have hLarge : ∀ p ∈ P, p ∉ caseCore C → 60000000000 ≤ p := by
    intro p hp hOut
    by_contra! hlt
    have hCase := simple_prime_cases_with_5502883387 hP E hm4 he hBase hp
      (fun h => hOut (Finset.mem_union_left _ h)) hlt
    have hCover := Finset.mem_union.mp (covers_candidates hCase)
    have hCmem : p ∈ C := by
      rcases hCover with hOptional | hException
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, hOptional⟩))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hException
      rcases hException with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hOut176 hp).elim
      · exact (hOut214 hp).elim
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact (hNo443 hp).elim
      · exact Finset.mem_insert_self _ _
      · exact (hNo443 (F1 4434685951 prime_4434685951 (by decide)
          (by decide) 35477487607 hp (by decide))).elim
      · exact (hn hp).elim
    exact hOut (Finset.mem_union_right _ hCmem)
  have hOldCore : coreWith131071 ⊆ P :=
    (by decide : coreWith131071 ⊆ coreWith5502883387).trans hBase
  have hBound (p : ℕ) (hp : p ∈ P) (_hout : p ∉ caseCore C) (hlo : 60000000000 ≤ p)
      (q : ℕ) (hq : q ∈ available C) (hd : q ∣ p + 1) : minimum275 q ≤ p := by
    unfold minimum275
    split
    · rename_i hEq
      rcases simple_source_gap_for_2751458011_of_core hP E hm4 hOldCore hp (hEq ▸ hd) with h | h
      · exact h.ge
      · exact (by decide : 22539944026111 ≤ 37001607331927).trans h
    split
    · rename_i hEq
      rcases simple_source_choices_with_5502883387 hP E hm4 hBase hp (hEq ▸ hd) with h | h | h
      · omega
      · exact h.ge
      · exact (by decide : 176092268383 ≤ 290629283201017).trans h
    split
    · rename_i hEq
      rcases simple_source_choices_with_7414796863 hP E hm4 hCore hp (hEq ▸ hd) with h | h
      · exact h.ge
      · exact (by decide : 15185503975423 ≤ 391605081522481).trans h
    · apply max_le hlo
      have hqP : q ∈ P := by
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hq).1 with h | h
        · exact hBase ((by decide : unassignedBase ⊆ coreWith5502883387) h)
        · exact hC h
      have hqOdd := (hP q hqP).1.eq_two_or_odd.resolve_left (hP q hqP).2
      have hqNd : ¬ 2 ∣ q := by omega
      obtain ⟨t, ht, heq⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 hqNd hd
      have hT := Nat.mul_le_mul_left (2 * q) (show 1 ≤ t by omega)
      rw [mul_one, ← heq] at hT
      omega
  have hupper := completed_core_balance_with_supplier_minima C minimum275 minimum275_pos
    hP E hm4 he hS hC41 hLarge hBound
  have hcap := numeric_cap275 (checked_cap275 D (Finset.mem_powerset.mpr hD) hCompat)
    (fun p hp => (hP p (hS hp)).1.pos)
  exact (not_le_of_gt hcap) hupper

end OMA.Erdos1052Z41With26407
