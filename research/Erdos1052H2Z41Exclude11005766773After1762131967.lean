import Erdos1052H2Z41SupplierBoundsAfter11005766773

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


private def weightedProduct (C : Finset ℕ) (bound : ℕ → ℕ) : ℚ :=
  ∏ q ∈ available C, ratio (bound q)

set_option maxHeartbeats 5000000 in
/-- A completed simple-prime core gives an abundance upper bound for any
per-factor source minima valid outside the core. -/
theorem completed_core_balance_with_supplier_minima {m e : ℕ} {P : Finset ℕ}
    (C : Finset ℕ) (bound : ℕ → ℕ) (hPositive : ∀ q, 1 < bound q)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e)
    (hCore : caseCore C ⊆ P) (hC41 : 41 ∉ C)
    (hLarge : ∀ p ∈ P, p ∉ caseCore C → 60000000000 ≤ p)
    (hBound : ∀ p ∈ P, p ∉ caseCore C → 60000000000 ≤ p →
      ∀ q ∈ available C, q ∣ p + 1 → bound q ≤ p) :
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 61) *
      (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (∏ p ∈ caseCore C, (1 + 1 / (p : ℚ))) *
      (weightedProduct C bound * (1 + 31 / (10 : ℚ) ^ 13)) := by
  classical
  let S := caseCore C
  let R := P \ S
  have hBaseSub : coreWith5502883387 ⊆ S := Finset.subset_union_left
  have hBase : coreWith5502883387 ⊆ P := hBaseSub.trans hCore
  have hOldCore : coreWith131071 ⊆ P :=
    (by decide : coreWith131071 ⊆ coreWith5502883387).trans hBase
  have hRP (p : ℕ) (hp : p ∈ R) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have hROut (p : ℕ) (hp : p ∈ R) : p ∉ S := (Finset.mem_sdiff.mp hp).2
  have hRlarge (p : ℕ) (hp : p ∈ R) : 60000000000 ≤ p := hLarge p (hRP p hp) (hROut p hp)
  have hprod (f : ℕ → ℕ) : ∏ p ∈ P, f p = (∏ p ∈ S, f p) * ∏ p ∈ R, f p := by
    have hsplit : S ∪ R = P := Finset.union_sdiff_of_subset hCore
    have hd : Disjoint S R := Finset.disjoint_sdiff
    rw [← hsplit, Finset.prod_union hd]
  let K := 41 ^ e * ∏ p ∈ S, p
  let K' := (1 + 41 ^ e) * ∏ p ∈ S, (p + 1)
  have E_R : (2 ^ m + 1) * K' * ∏ p ∈ R, (p + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ R, p := by
    have hE := E
    rw [hprod (fun p => p + 1), hprod (fun p : ℕ => p)] at hE
    simpa only [K, K', mul_assoc] using hE
  have hFortyOne : Nat.Prime 41 := by norm_num
  have hKold : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hFortyOne).mp (hc.dvd_of_dvd_pow hd))
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ insert 41 S := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h | h
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hKold c hc h)))
    · obtain ⟨q, hq, hcd⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
      exact Finset.mem_insert_of_mem ((Nat.prime_dvd_prime_iff_eq hc (hP q (hCore hq)).1).mp hcd ▸ hq)
  have hKpos : 0 < K := by
    apply Nat.mul_pos (by positivity)
    exact Finset.prod_pos fun p hp => (hP p (hCore hp)).1.pos
  have hβ (p : ℕ) (hp : p ∈ R) : 1 + 1 / (p : ℚ) ≤ ratio p ∧
      ratio p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    ⟨one_add_le_B (hP p (hRP p hp)).1.two_le, le_rfl⟩
  obtain ⟨L, hLR, hLF, hMain⟩ := master_gen (fun p hp => hP p (hRP p hp)) hK hKpos E_R ratio hβ
    (fun p hp c hc hd hl hneq => False.elim (hneq rfl))
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hFortyOne (by decide) E hm4
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hKold E

  have hAvailSub : available C ⊆ S := by
    intro q hq
    have hqb := (Finset.mem_filter.mp hq).1
    rcases Finset.mem_union.mp hqb with hb | hc
    · exact hBaseSub ((by decide : unassignedBase ⊆ coreWith5502883387) hb)
    · exact Finset.mem_union_right _ hc
  have hcn41 : (41 : ℕ) ∉ S := by
    intro h
    rcases Finset.mem_union.mp h with hBase41 | hCmem41
    · exact (by decide : (41 : ℕ) ∉ coreWith5502883387) hBase41
    · exact hC41 hCmem41
  have hAvail (p : ℕ) (hp : p ∈ L) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41)
      (hd : q ∣ p + 1) : q ∈ available C := by
    have hqS := (Finset.mem_insert.mp (hLF p hp q hq hq2 hd)).resolve_left hq41
    have hPartition :
        ∀ q ∈ coreWith5502883387, q ∈ unassignedBase ∨ q = 5 ∨
          ∃ v ∈ coreWith5502883387, q ∣ v + 1 := by decide
    have notAssigned (v : ℕ) (hv : v ∈ S) (hvd : q ∣ v + 1) : False := by
      have heq := F3 q hq hq2 (Finset.notMem_singleton.mpr hq41) p (hRP p (hLR hp))
        v (hCore hv) hd hvd
      exact hROut p (hLR hp) (heq.symm ▸ hv)
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rcases Finset.mem_union.mp hqS with hqB | hqC
      · rcases hPartition q hqB with hU | rfl | ⟨v, hv, hvd⟩
        · exact Finset.mem_union_left _ hU
        · exact (h5no p (hRP p (hLR hp)) hd).elim
        · exact (notAssigned v (hBaseSub hv) hvd).elim
      · exact Finset.mem_union_right _ hqC
    · rintro ⟨v, hv, hvd⟩
      exact notAssigned v (Finset.mem_union_right _ hv) hvd
  let hasAvailableFactor := fun p : ℕ => ∃ q ∈ available C, q ∣ p + 1
  let U := L.filter hasAvailableFactor
  let T := L.filter (fun p => ¬ hasAvailableFactor p)
  have hPure : ∏ p ∈ T, ratio p ≤ 1 + 31 / (10 : ℚ) ^ 13 := by
    have hForm : ∀ p ∈ T, ∃ k j, 1 ≤ k ∧ p + 1 = 2 ^ k * 41 ^ j := by
      intro p hpT
      obtain ⟨hpL, hpNo⟩ := Finset.mem_filter.mp hpT
      obtain ⟨k, j, heq⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 41)
        (Nat.succ_ne_zero p) (by
          intro q hq hq2 hd
          by_contra! hn
          exact hpNo ⟨q, hAvail p hpL q hq hq2 hn hd, hd⟩)
      refine ⟨k, j, ?_, heq⟩
      by_contra! hk
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at heq
      have hodd := (hP p (hRP p (hLR hpL))).1.eq_two_or_odd.resolve_left
        (hP p (hRP p (hLR hpL))).2
      have h41odd : (41 ^ j : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    refine large_pure_leaf_product_bound
      (fun p hp => (hP p (hRP p (hLR (Finset.mem_filter.mp hp).1))).1) ?_ hForm
    intro p hp
    obtain ⟨i, j, hi, heq⟩ := hForm p hp
    have hpE : p = 2 ^ i * 41 ^ j - 1 := by omega
    exact hpE.symm ▸ pure_prime_large hi (hpE ▸ (hP p (hRP p (hLR (Finset.mem_filter.mp hp).1))).1)
      ((by decide : 14825182783 ≤ 60000000000).trans
        (hpE ▸ hRlarge p (hLR (Finset.mem_filter.mp hp).1)))
  have hMixed : ∏ p ∈ U, ratio p ≤ weightedProduct C bound := by
    have hd (p : ℕ) (hp : p ∈ U) : ∃ q ∈ available C, q ∣ p + 1 :=
      (Finset.mem_filter.mp hp).2
    choose! f hf using hd
    have hFL (p : ℕ) (hp : p ∈ U) : p ∈ R := hLR (Finset.mem_filter.mp hp).1

    have hmin (p : ℕ) (hp : p ∈ U) : bound (f p) ≤ p :=
      hBound p (hRP p (hFL p hp)) (hROut p (hFL p hp)) (hRlarge p (hFL p hp)) (f p)
        (hf p hp).1 (hf p hp).2
    have hInj : Set.InjOn f U := by
      intro p hp q hq heq
      have hpU : p ∈ U := hp
      have hqU : q ∈ U := hq
      let qFactor := f p
      have hcMem : qFactor ∈ available C := (hf p hpU).1
      have hcPrime := (hP qFactor (hCore (hAvailSub hcMem))).1
      have hc2 := (hP qFactor (hCore (hAvailSub hcMem))).2
      have hc41 : qFactor ∉ ({41} : Finset ℕ) := by
        intro hh
        exact hcn41 (Finset.mem_singleton.mp hh ▸ hAvailSub hcMem)
      have hqD : qFactor ∣ q + 1 := by
        dsimp [qFactor]
        rw [heq]
        exact (hf q hqU).2
      exact F3 qFactor hcPrime hc2 hc41 p (hRP p (hFL p hpU)) q (hRP q (hFL q hqU))
        (hf p hpU).2 hqD
    calc
      ∏ p ∈ U, ratio p ≤ ∏ p ∈ U, ratio (bound (f p)) :=
        Finset.prod_le_prod
          (fun p hp => B_nonneg (hP p (hRP p (hFL p hp))).1.one_lt.le)
          (fun p hp => ratio_le_of_le (hPositive (f p)) (hmin p hp))
      _ = ∏ q ∈ U.image f, ratio (bound q) := (Finset.prod_image (f := fun q => ratio (bound q)) hInj).symm
      _ ≤ weightedProduct C bound := Finset.prod_le_prod_of_subset_of_one_le
        (by intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            exact (hf p hp).1)
        (fun q _ => zero_le_one.trans (ratio_one_le (hPositive q)))
        (fun q _ _ => ratio_one_le (hPositive q))
  have hT0 : 0 ≤ ∏ p ∈ T, ratio p := Finset.prod_nonneg fun p hp =>
    B_nonneg (hP p (hRP p (hLR (Finset.mem_filter.mp hp).1))).1.one_lt.le
  have hSup0 : 0 ≤ weightedProduct C bound :=
    Finset.prod_nonneg fun q _ => zero_le_one.trans (ratio_one_le (hPositive q))
  have hProduct : ∏ p ∈ L, ratio p ≤ weightedProduct C bound * (1 + 31 / (10 : ℚ) ^ 13) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L hasAvailableFactor]
    exact mul_le_mul hMixed hPure hT0 hSup0
  have hRatio :
      ((K' : ℚ) / K) = (((1 + 41 ^ e : ℕ) : ℚ) / ((41 ^ e : ℕ) : ℚ)) *
        ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
    simp only [K, K', Nat.cast_mul, Nat.cast_prod]
    rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have hpn : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p (hCore hp)).1.ne_zero
    push_cast
    field_simp
  have hm61 := exponent_ge_61_with_131071 hP E hOldCore
  have hmpow : (2 : ℚ) ^ 61 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm61
  have hmBound : 1 + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / (2 : ℚ) ^ 61 :=
    add_le_add (le_refl (1 : ℚ)) (one_div_le_one_div_of_le (by positivity) hmpow)
  have heBound := kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he
  have hCore0 : 0 ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun p _ => by positivity
  have hCoefficients := mul_le_mul_of_nonneg_right
    (mul_le_mul hmBound heBound (by positivity) (by positivity)) hCore0
  have hProd0 : 0 ≤ ∏ p ∈ L, ratio p := Finset.prod_nonneg fun p hp =>
    B_nonneg (hP p (hRP p (hLR hp))).1.one_lt.le
  have hFinish := mul_le_mul hCoefficients hProduct hProd0 (mul_nonneg (by positivity) hCore0)
  rw [hRatio, ← mul_assoc] at hMain
  exact hMain.trans hFinish


private def strengthenedMinimum (q : ℕ) : ℕ :=
  if q = 166783 then 2 * 166783 * 1048576 - 1
  else if q = 2096893 then 2 * 2096893 * 131072 - 1
  else if q = 1762131967 then 2 * 1762131967 * 256 - 1
  else if q = 11005766773 then 2 * 11005766773 * 32 - 1
  else minimum q

private theorem strengthened_pos (q : ℕ) : 1 < strengthenedMinimum q := by
  unfold strengthenedMinimum
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split
  · decide
  · exact minimum_pos q

private def numerator110 (C : Finset ℕ) : ℕ :=
  (2 ^ 61 + 1) * (1 + 41 ^ 32) * (10 ^ 13 + 31) *
    (∏ p ∈ caseCore C, (p + 1)) * ∏ q ∈ available C, (strengthenedMinimum q + 1)

private def denominator110 (C : Finset ℕ) : ℕ :=
  2 ^ 61 * 41 ^ 32 * 10 ^ 13 *
    (∏ p ∈ caseCore C, p) * ∏ q ∈ available C, (strengthenedMinimum q - 1)

private def optionalPrimes : Finset ℕ := {45979404571, 55379492863}
private def with110 (D : Finset ℕ) : Finset ℕ := insert 11005766773 (insert 1762131967 D)

set_option maxHeartbeats 2200000 in
private theorem checked_cap110 :
    ∀ D ∈ optionalPrimes.powerset, numerator110 (with110 D) <
      2 * denominator110 (with110 D) := by decide

set_option maxHeartbeats 2200000 in
private theorem numeric_cap110 {C : Finset ℕ} (hn : numerator110 C < 2 * denominator110 C) (hcorePos : ∀ p ∈ caseCore C, 0 < p) :
    (1 + 1 / (2 : ℚ) ^ 61) *
      (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (∏ p ∈ caseCore C, (1 + 1 / (p : ℚ))) *
      (weightedProduct C strengthenedMinimum * (1 + 31 / (10 : ℚ) ^ 13)) < 2 := by
  have hcPos : 0 < ∏ p ∈ caseCore C, p := Finset.prod_pos hcorePos
  have hsPos : 0 < ∏ q ∈ available C, (strengthenedMinimum q - 1) :=
    Finset.prod_pos fun q _ => Nat.sub_pos_of_lt (strengthened_pos q)
  have hdPos : 0 < denominator110 C := by
    unfold denominator110
    exact Nat.mul_pos (Nat.mul_pos (by decide) hcPos) hsPos
  have hR : (numerator110 C : ℚ) / denominator110 C < 2 :=
    (div_lt_iff₀ (by exact_mod_cast hdPos)).mpr (by exact_mod_cast hn)
  have hCP : (∏ p ∈ caseCore C, (1 + 1 / (p : ℚ))) =
      ((∏ p ∈ caseCore C, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ caseCore C, p : ℕ) : ℚ) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    push_cast
    have hp' : (0 : ℚ) < p := by exact_mod_cast hcorePos p hp
    field_simp
  have hSP : weightedProduct C strengthenedMinimum =
      ((∏ q ∈ available C, (strengthenedMinimum q + 1) : ℕ) : ℚ) /
        ((∏ q ∈ available C, (strengthenedMinimum q - 1) : ℕ) : ℚ) := by
    unfold weightedProduct
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro q _hq
    unfold ratio
    rw [Nat.cast_add, Nat.cast_sub (Nat.one_le_of_lt (strengthened_pos q)), Nat.cast_one]
  rw [hCP, hSP]
  unfold numerator110 denominator110 at hR
  push_cast at hR ⊢
  simp only [div_eq_mul_inv, mul_inv_rev] at hR ⊢
  convert hR using 1
  ring

/-- The branch with both 1762131967 and 11005766773 has no solution
to the divisor balance in the large fourth core. -/
theorem excludes_11005766773_after_1762131967 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith1762131967 ⊆ P) :
    11005766773 ∉ P := by
  classical
  intro h110
  let D := P.filter (fun p => p ∈ optionalPrimes)
  let C := with110 D
  have hBase : coreWith5502883387 ⊆ P := fun _ h => hCore (Finset.mem_insert_of_mem h)
  have hD : D ⊆ optionalPrimes := fun _ hp => (Finset.mem_filter.mp hp).2
  have hC : C ⊆ P := Finset.insert_subset h110
    (Finset.insert_subset (hCore (by decide)) (Finset.filter_subset _ _))
  have hS : caseCore C ⊆ P := Finset.union_subset hBase hC
  have hC41 : 41 ∉ C := by
    intro h
    simp only [C, with110, Finset.mem_insert] at h
    rcases h with h | h | h
    · exact (by decide : (41 : ℕ) ≠ 11005766773) h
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
      · exact (incompatible_7414796863_and_11005766773_with_1762131967 hP E hCore hp h110).elim
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hp, by decide⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hp, by decide⟩))
    exact hOut (Finset.mem_union_right _ hpC)
  have hCore110 : coreWith11005766773 ⊆ P := Finset.insert_subset h110 hCore
  have hOldCore : coreWith131071 ⊆ P :=
    (by decide : coreWith131071 ⊆ coreWith5502883387).trans hBase
  have hBound (p : ℕ) (hp : p ∈ P) (_hout : p ∉ caseCore C) (hlo : 60000000000 ≤ p)
      (q : ℕ) (hq : q ∈ available C) (hd : q ∣ p + 1) : strengthenedMinimum q ≤ p := by
    unfold strengthenedMinimum
    split
    · rename_i hEq
      apply supplier_lower_bound_after_11005766773 0 hP E hm4 hCore110 hp hlo
      change 166783 ∣ p + 1
      exact hEq ▸ hd
    split
    · rename_i hEq
      apply supplier_lower_bound_after_11005766773 1 hP E hm4 hCore110 hp hlo
      change 2096893 ∣ p + 1
      exact hEq ▸ hd
    split
    · rename_i hEq
      apply supplier_lower_bound_after_11005766773 2 hP E hm4 hCore110 hp hlo
      change 1762131967 ∣ p + 1
      exact hEq ▸ hd
    split
    · rename_i hEq
      apply supplier_lower_bound_after_11005766773 3 hP E hm4 hCore110 hp hlo
      change 11005766773 ∣ p + 1
      exact hEq ▸ hd
    unfold minimum
    split
    · rename_i hEq
      rcases supplier_gap_16777183_with_1048447 hP E hm4 hOldCore
          (hBase (by decide)) hp (hEq ▸ hd) with h | ⟨h, _⟩ | h
      · exact (hn275 (h ▸ hp)).elim
      · exact h.ge
      · exact (by decide : 451104896503 ≤ 3609912911743).trans h
    · apply max_le hlo
      have hqBase := (Finset.mem_filter.mp hq).1
      have hqP : q ∈ P := by
        rcases Finset.mem_union.mp hqBase with h | h
        · exact hBase ((by decide : unassignedBase ⊆ coreWith5502883387) h)
        · exact hC h
      have hqOdd := (hP q hqP).1.eq_two_or_odd.resolve_left (hP q hqP).2
      have hqNd : ¬ 2 ∣ q := by omega
      obtain ⟨t, ht, heq⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 hqNd hd
      have hT := Nat.mul_le_mul_left (2 * q) (show 1 ≤ t by omega)
      rw [mul_one, ← heq] at hT
      omega
  have hupper := completed_core_balance_with_supplier_minima C strengthenedMinimum strengthened_pos
    hP E hm4 he hS hC41 hLarge hBound
  have hcap := numeric_cap110 (checked_cap110 D (Finset.mem_powerset.mpr hD))
    (fun p hp => (hP p (hS hp)).1.pos)
  exact (not_le_of_gt hcap) hupper

/-- In the large fourth core, 1762131967 forces 7414796863. -/
theorem requires_7414796863_after_1762131967 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith1762131967 ⊆ P) :
    7414796863 ∈ P :=
  (requires_7414796863_or_11005766773_after_1762131967 hP E hm4 he hCore).resolve_right
    (excludes_11005766773_after_1762131967 hP E hm4 he hCore)

end OMA.Erdos1052Z41With26407
