import Erdos1052H2Z41SharedPairCore

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_nonneg two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 kk_le)
open private ratio from Erdos1052H2Z41With26407Cap
open private pure_prime_large ratio_one_le ratio_le_of_le from Erdos1052H2Z41LimitSharedSource

private def assignedPair (c : Small3361Source) (b : Bool) : Finset ℕ :=
  let base := ({3, 7, 13, 127, 163, 1303, 3301, 8191, 131071, 524287, 1048447, 4194271,
    33554167, 26407, 16777183} : Finset ℕ)
  let with3361 := match c with
    | .absent => base
    | _ => insert 3361 base
  if b then insert 166783 with3361 else with3361

private def knownPairSuppliers (c : Small3361Source) (b : Bool) : Finset ℕ :=
  let base := ({5, 13, 1303, 3301, 26407, 166783, 1048447, 2096893, 4194271, 16777183,
    33554167, 1772129775937, 2751458011} : Finset ℕ)
  let with3361 := match c with
    | .absent => base
    | .prime14825182783 => insert 14825182783 base
    | .prime28194111487 => insert 28194111487 base
  if b then insert 45979404571 with3361 else with3361

private def supplierMinimum (q : ℕ) : ℕ :=
  if q = 1772129775937 then 3544259551873 else 448141918207

private def supplierProduct (c : Small3361Source) (b : Bool) : ℚ :=
  ∏ q ∈ unassignedSharedPair c b, ratio (supplierMinimum q)

private theorem supplierMinimum_pos (q : ℕ) : 1 < supplierMinimum q := by
  unfold supplierMinimum
  split <;> decide

set_option maxHeartbeats 3000000 in
private theorem numeric_cap (c : Small3361Source) (b : Bool) :
    (1 + 1 / (2 : ℚ) ^ 61) *
      (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (∏ p ∈ enlargedSharedPairCore c b, (1 + 1 / (p : ℚ))) *
      (supplierProduct c b * (1 + 31 / (10 : ℚ) ^ 13)) < 2 := by
  cases c <;> cases b <;> norm_num [enlargedSharedPairCore, sharedPairCore, sharedSourceCore,
    coreWith33554167, coreWith131071, supplierProduct, unassignedSharedPair, supplierMinimum,
    ratio, Finset.prod_insert, Finset.prod_singleton]

set_option maxHeartbeats 3000000 in
/-- The normalized divisor balance rules out every way to extend the paired
shared-source core by the possible small simple sources. -/
theorem impossible_enlarged_shared_pair {m e : ℕ} {P : Finset ℕ}
    (c : Small3361Source) (b : Bool) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : enlargedSharedPairCore c b ⊆ P)
    (hSmall : ∀ q ∈ smallSourcesSharedPair, q ∈ P → q ∈ enlargedSharedPairCore c b) : False := by
  classical
  let S := enlargedSharedPairCore c b
  let R := P \ S
  have hOldCore : coreWith131071 ⊆ P := by
    have hs : coreWith131071 ⊆ S := by cases c <;> cases b <;> decide
    exact hs.trans hCore
  have hRP (p : ℕ) (hp : p ∈ R) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have hROut (p : ℕ) (hp : p ∈ R) : p ∉ S := (Finset.mem_sdiff.mp hp).2
  have hRlarge (p : ℕ) (hp : p ∈ R) : 448141918207 ≤ p :=
    additional_prime_bound_shared_pair c b hP E hm4 hCore hSmall (hRP p hp) (hROut p hp)
  have hRlow (p : ℕ) (hp : p ∈ R) : 14825182783 ≤ p :=
    (show 14825182783 ≤ 448141918207 by decide).trans (hRlarge p hp)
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
  have hPartition : ∀ q ∈ S, q ∈ unassignedSharedPair c b ∨ q ∈ assignedPair c b ∨ q = 5 := by
    cases c <;> cases b <;> decide
  have hKnown : knownPairSuppliers c b ⊆ S := by cases c <;> cases b <;> decide
  have hAssigned : ∀ q ∈ assignedPair c b, ∃ v ∈ knownPairSuppliers c b, q ∣ v + 1 := by
    cases c <;> cases b <;> decide
  have hAvail (p : ℕ) (hp : p ∈ L) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41)
      (hd : q ∣ p + 1) : q ∈ unassignedSharedPair c b := by
    have hqS := (Finset.mem_insert.mp (hLF p hp q hq hq2 hd)).resolve_left hq41
    rcases hPartition q hqS with ha | hdq | rfl
    · exact ha
    · obtain ⟨v, hv, hvd⟩ := hAssigned q hdq
      have heq := F3 q hq hq2 (Finset.notMem_singleton.mpr hq41) p (hRP p (hLR hp))
        v (hCore (hKnown hv)) hd hvd
      exact (hROut p (hLR hp) (heq.symm ▸ hKnown hv)).elim
    · exact (h5no p (hRP p (hLR hp)) hd).elim
  let hasAvailableFactor := fun p : ℕ => ∃ q ∈ unassignedSharedPair c b, q ∣ p + 1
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
      (hpE ▸ hRlow p (hLR (Finset.mem_filter.mp hp).1))
  have hMixed : ∏ p ∈ U, ratio p ≤ supplierProduct c b := by
    have hd (p : ℕ) (hp : p ∈ U) : ∃ q ∈ unassignedSharedPair c b, q ∣ p + 1 :=
      (Finset.mem_filter.mp hp).2
    choose! f hf using hd
    have hFL (p : ℕ) (hp : p ∈ U) : p ∈ R := hLR (Finset.mem_filter.mp hp).1
    have hmin (p : ℕ) (hp : p ∈ U) : supplierMinimum (f p) ≤ p := by
      unfold supplierMinimum
      split
      · rename_i hq
        exact supplier_minimum_for_shared_source (hP p (hRP p (hFL p hp))).1
          (hP p (hRP p (hFL p hp))).2 (hq ▸ (hf p hp).2)
      · exact hRlarge p (hFL p hp)
    have hInj : Set.InjOn f U := by
      intro p hp q hq heq
      have hpU : p ∈ U := hp
      have hqU : q ∈ U := hq
      let qFactor := f p
      have hcMem : qFactor ∈ unassignedSharedPair c b := (hf p hpU).1
      have hCS : unassignedSharedPair c b ⊆ S := by cases c <;> cases b <;> decide
      have hcPrime := (hP qFactor (hCore (hCS hcMem))).1
      have hc2 := (hP qFactor (hCore (hCS hcMem))).2
      have hc41 : qFactor ∉ ({41} : Finset ℕ) := by
        have hcU : (41 : ℕ) ∉ unassignedSharedPair c b := by cases c <;> cases b <;> decide
        intro hh
        exact hcU (Finset.mem_singleton.mp hh ▸ hcMem)
      have hqD : qFactor ∣ q + 1 := by
        dsimp [qFactor]
        rw [heq]
        exact (hf q hqU).2
      exact F3 qFactor hcPrime hc2 hc41 p (hRP p (hFL p hpU)) q (hRP q (hFL q hqU))
        (hf p hpU).2 hqD
    calc
      ∏ p ∈ U, ratio p ≤ ∏ p ∈ U, ratio (supplierMinimum (f p)) :=
        Finset.prod_le_prod
          (fun p hp => B_nonneg (hP p (hRP p (hFL p hp))).1.one_lt.le)
          (fun p hp => ratio_le_of_le (supplierMinimum_pos (f p)) (hmin p hp))
      _ = ∏ q ∈ U.image f, ratio (supplierMinimum q) := (Finset.prod_image (f := fun q => ratio (supplierMinimum q)) hInj).symm
      _ ≤ supplierProduct c b := Finset.prod_le_prod_of_subset_of_one_le
        (by intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            exact (hf p hp).1)
        (fun q _ => zero_le_one.trans (ratio_one_le (supplierMinimum_pos q)))
        (fun q _ _ => ratio_one_le (supplierMinimum_pos q))
  have hT0 : 0 ≤ ∏ p ∈ T, ratio p := Finset.prod_nonneg fun p hp =>
    B_nonneg (hP p (hRP p (hLR (Finset.mem_filter.mp hp).1))).1.one_lt.le
  have hSup0 : 0 ≤ supplierProduct c b :=
    Finset.prod_nonneg fun q _ => zero_le_one.trans (ratio_one_le (supplierMinimum_pos q))
  have hProduct : ∏ p ∈ L, ratio p ≤ supplierProduct c b * (1 + 31 / (10 : ℚ) ^ 13) := by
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
  exact (not_le_of_gt (numeric_cap c b)) (hMain.trans hFinish)

/-- The common source 1772129775937 cannot occur with both of the
additional primes 2147483647 and 2751458011. -/
theorem impossible_shared_pair {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : sharedPairCore ⊆ P) : False := by
  by_cases h148 : 14825182783 ∈ P
  · have h281 := incompatible_small_3361_sources_in_shared_pair hP E hCore h148
    by_cases h459 : 45979404571 ∈ P
    · refine impossible_enlarged_shared_pair .prime14825182783 true hP E hm4 he (Finset.insert_subset h459 (Finset.insert_subset h148 hCore)) ?_
      intro p hp hpP
      simp only [smallSourcesSharedPair, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · decide
      · exact (h281 hpP).elim
      · decide
    · refine impossible_enlarged_shared_pair .prime14825182783 false hP E hm4 he (Finset.insert_subset h148 hCore) ?_
      intro p hp hpP
      simp only [smallSourcesSharedPair, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · decide
      · exact (h281 hpP).elim
      · exact (h459 hpP).elim
  · by_cases h281 : 28194111487 ∈ P
    · by_cases h459 : 45979404571 ∈ P
      · refine impossible_enlarged_shared_pair .prime28194111487 true hP E hm4 he (Finset.insert_subset h459 (Finset.insert_subset h281 hCore)) ?_
        intro p hp hpP
        simp only [smallSourcesSharedPair, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact (h148 hpP).elim
        · decide
        · decide
      · refine impossible_enlarged_shared_pair .prime28194111487 false hP E hm4 he (Finset.insert_subset h281 hCore) ?_
        intro p hp hpP
        simp only [smallSourcesSharedPair, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact (h148 hpP).elim
        · decide
        · exact (h459 hpP).elim
    · by_cases h459 : 45979404571 ∈ P
      · refine impossible_enlarged_shared_pair .absent true hP E hm4 he (Finset.insert_subset h459 hCore) ?_
        intro p hp hpP
        simp only [smallSourcesSharedPair, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact (h148 hpP).elim
        · exact (h281 hpP).elim
        · decide
      · refine impossible_enlarged_shared_pair .absent false hP E hm4 he hCore ?_
        intro p hp hpP
        simp only [smallSourcesSharedPair, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact (h148 hpP).elim
        · exact (h281 hpP).elim
        · exact (h459 hpP).elim

/-- Exactly one of the two additional primes can occur in the shared-source core. -/
theorem exactly_one_of_2147483647_and_2751458011_with_shared_source {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : sharedSourceCore ⊆ P) :
    (2147483647 ∈ P ∧ 2751458011 ∉ P) ∨ (2751458011 ∈ P ∧ 2147483647 ∉ P) := by
  have hBoth (h214 : 2147483647 ∈ P) (h275 : 2751458011 ∈ P) : False :=
    impossible_shared_pair hP E hm4 he (Finset.insert_subset h214 (Finset.insert_subset h275 hCore))
  rcases requires_2147483647_or_2751458011_with_shared_source hP E hm4 he hCore with h214 | h275
  · exact Or.inl ⟨h214, hBoth h214⟩
  · exact Or.inr ⟨h275, fun h214 => hBoth h214 h275⟩

end OMA.Erdos1052Z41With26407
