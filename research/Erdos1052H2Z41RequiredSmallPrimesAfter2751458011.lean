import Erdos1052H2Z41Source2751458011With5502883387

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
  if q = 2751458011 then 22539944026111 else max 60000000000 (2 * q - 1)

private theorem minimum275_pos (q : ℕ) : 1 < minimum275 q := by
  unfold minimum275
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
  {11005766773, 14555644027, 14825182783, 28194111487, 45979404571, 55379492863}

private theorem covers_candidates :
    smallAdditionalPrimesWith5502883387 ⊆ optionalPrimes ∪
      ({1762131967, 2147483647, 2751458011, 4434685951, 7414796863, 35477487607} : Finset ℕ) := by
  decide

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 16384 in
private theorem checked_cap275 :
    ∀ D ∈ optionalPrimes.powerset, compatible D →
      numerator275 (insert 2751458011 D) < 2 * denominator275 (insert 2751458011 D) := by decide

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
/-- With 2751458011 following 5502883387, the small-prime balance
forces 4434685951 or 7414796863. -/
theorem requires_4434685951_or_7414796863_after_2751458011 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith2751458011And5502883387 ⊆ P) :
    4434685951 ∈ P ∨ 7414796863 ∈ P := by
  classical
  by_contra hn
  have h275 : 2751458011 ∈ P := hCore (by decide)
  have hBase : coreWith5502883387 ⊆ P := fun _ h => hCore (Finset.mem_insert_of_mem h)
  have hOut176 := excludes_1762131967_with_5502883387 hP E hm4 he hBase
  have hOut214 : 2147483647 ∉ P := by
    intro h214
    obtain ⟨_, _, huniq⟩ := unique_2147483647_or_2751458011_with_5502883387 hP E hm4 he hBase
    have hEq275 := huniq 2751458011 ⟨h275, Or.inr rfl⟩
    have hEq214 := huniq 2147483647 ⟨h214, Or.inl rfl⟩
    exact (by decide : (2147483647 : ℕ) ≠ 2751458011) (hEq214.trans hEq275.symm)
  let D := P.filter fun p => p ∈ optionalPrimes
  let C := insert 2751458011 D
  have hD : D ⊆ optionalPrimes := fun _ hp => (Finset.mem_filter.mp hp).2
  have hDP : D ⊆ P := Finset.filter_subset _ _
  have hC : C ⊆ P := Finset.insert_subset h275 hDP
  have hS : caseCore C ⊆ P := Finset.union_subset hBase hC
  have hC41 : 41 ∉ C := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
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
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, hOptional⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hException
      rcases hException with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hOut176 hp).elim
      · exact (hOut214 hp).elim
      · exact Finset.mem_insert_self _ _
      · exact (hn (Or.inl hp)).elim
      · exact (hn (Or.inr hp)).elim
      · exact (hn (Or.inl (F1 4434685951 prime_4434685951 (by decide)
          (by decide) 35477487607 hp (by decide)))).elim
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

/-- The least simple prime outside the core is 4434685951 or 7414796863. -/
theorem least_additional_prime_after_2751458011 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith2751458011And5502883387 ⊆ P) :
    ∃ p ∈ P, p ∉ coreWith2751458011And5502883387 ∧
      (p = 4434685951 ∨ p = 7414796863) ∧
      ∀ q ∈ P, q ∉ coreWith2751458011And5502883387 → p ≤ q := by
  have h275 : 2751458011 ∈ P := hCore (by decide)
  have hBase : coreWith5502883387 ⊆ P := fun _ h => hCore (Finset.mem_insert_of_mem h)
  have hOut176 := excludes_1762131967_with_5502883387 hP E hm4 he hBase
  have hOut214 : 2147483647 ∉ P := by
    intro h214
    obtain ⟨_, _, huniq⟩ := unique_2147483647_or_2751458011_with_5502883387 hP E hm4 he hBase
    have hEq275 := huniq 2751458011 ⟨h275, Or.inr rfl⟩
    have hEq214 := huniq 2147483647 ⟨h214, Or.inl rfl⟩
    exact (by decide : (2147483647 : ℕ) ≠ 2751458011) (hEq214.trans hEq275.symm)
  have small_cases :
      ∀ q ∈ smallAdditionalPrimesWith5502883387, q < 7414796863 →
        q = 1762131967 ∨ q = 2147483647 ∨ q = 2751458011 ∨ q = 4434685951 := by decide
  have hNoBelow (q : ℕ) (hq : q ∈ P) (hout : q ∉ coreWith2751458011And5502883387)
      (hsmall : q < 7414796863) : q = 4434685951 := by
    have hcase := simple_prime_cases_with_5502883387 hP E hm4 he hBase hq
      (fun h => hout (Finset.mem_insert_of_mem h)) (hsmall.trans (by decide))
    rcases small_cases q hcase hsmall with rfl | rfl | rfl | h
    · exact (hOut176 hq).elim
    · exact (hOut214 hq).elim
    · exact (hout (by decide)).elim
    · exact h
  by_cases h443 : 4434685951 ∈ P
  · refine ⟨4434685951, h443, by decide, Or.inl rfl, ?_⟩
    intro q hq hout
    by_contra! hsmall
    exact (Nat.ne_of_lt hsmall) (hNoBelow q hq hout (hsmall.trans (by decide)))
  · have h741 := (requires_4434685951_or_7414796863_after_2751458011 hP E hm4 he hCore).resolve_left h443
    refine ⟨7414796863, h741, by decide, Or.inr rfl, ?_⟩
    intro q hq hout
    by_contra! hsmall
    exact h443 (hNoBelow q hq hout hsmall ▸ hq)

/-- The core in which both of the next small candidates are present. -/
def coreWith4434685951And7414796863 : Finset ℕ :=
  insert 7414796863 (insert 4434685951 coreWith2751458011And5502883387)

/-- The exact divisor-abundance cutoff after both further primes have appeared. -/
theorem cutoff_after_4434685951_and_7414796863 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hCore : coreWith4434685951And7414796863 ⊆ P) (hp : p ∈ P)
    (hout : p ∉ coreWith4434685951And7414796863) : 24776793656 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (24776793655 : ℚ)) *
      ∏ q ∈ coreWith4434685951And7414796863, (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith4434685951And7414796863, coreWith2751458011And5502883387,
      coreWith5502883387, coreWith33554167, coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hCore hcap p hp hout)

/-- In this core, only these three additional simple primes can occur below 60000000000. -/
def remainingAfter443And741 : Finset ℕ := {28194111487, 35477487607, 45979404571}

theorem cases_after_4434685951_and_7414796863 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he : 32 ≤ e)
    (hCore : coreWith4434685951And7414796863 ⊆ P)
    (hp : p ∈ P) (hout : p ∉ coreWith4434685951And7414796863) (hsmall : p < 60000000000) :
    p ∈ remainingAfter443And741 := by
  have hsub : coreWith5502883387 ⊆ coreWith4434685951And7414796863 := by decide
  have hprev := simple_prime_cases_with_5502883387 hP E hm4 he (hsub.trans hCore) hp
    (fun h => hout (hsub h)) hsmall
  have hlo := cutoff_after_4434685951_and_7414796863 hP E hCore hp hout
  have hcase :
      ∀ q ∈ smallAdditionalPrimesWith5502883387, 24776793656 ≤ q →
        q = 55379492863 ∨ q ∈ remainingAfter443And741 := by decide
  rcases hcase p hprev hlo with rfl | hc
  · have hz : Nat.Prime 41 := by norm_num
    have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
      fun c hc hcd => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
    obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
    have heq := F3 26407 (hP _ (hCore (by decide))).1 (by decide) (by decide)
      55379492863 hp 4434685951 (hCore (by decide)) (by decide) (by decide)
    exact ((by decide : (55379492863 : ℕ) ≠ 4434685951) heq).elim
  · exact hc

/-- At most one of the three remaining small primes can occur. -/
theorem at_most_one_small_prime_after_4434685951_and_7414796863 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hCore : coreWith4434685951And7414796863 ⊆ P) :
    (P ∩ remainingAfter443And741).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  have hpCase := (Finset.mem_inter.mp hp).2
  have hqCase := (Finset.mem_inter.mp hq).2
  by_contra hne
  have hDisjoint :
      ∀ p ∈ remainingAfter443And741, p ∉ coreWith4434685951And7414796863 := by decide
  have hqOutside : q ∉ insert p coreWith4434685951And7414796863 := fun h =>
    (Finset.mem_insert.mp h).elim (fun hEq => hne hEq.symm) (hDisjoint q hqCase)
  have hcap :
      ∀ p ∈ remainingAfter443And741, ∀ q ∈ remainingAfter443And741, p ≠ q →
        (2 : ℚ) ≤ (1 + 1 / (q : ℚ)) *
          ∏ r ∈ insert p coreWith4434685951And7414796863, (1 + 1 / (r : ℚ)) := by
    intro p hp q hq hn
    simp only [remainingAfter443And741, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> try contradiction
    all_goals norm_num [coreWith4434685951And7414796863, coreWith2751458011And5502883387,
      coreWith5502883387, coreWith33554167, coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  have hlt := OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E
    (Finset.insert_subset (Finset.mem_inter.mp hp).1 hCore)
    (hcap p hpCase q hqCase hne) q (Finset.mem_inter.mp hq).1 hqOutside
  exact Nat.lt_irrefl q hlt

end OMA.Erdos1052Z41With26407
