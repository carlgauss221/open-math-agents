import Erdos1052H2Z41CoreWith2147483647

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_nonneg two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 kk_le)
open private ratio from Erdos1052H2Z41With26407Cap
open private pure_prime_large ratio_one_le ratio_le_of_le from Erdos1052H2Z41LimitSharedSource
open private base_subset_enlarged from Erdos1052H2Z41CoreWith2147483647

private def unassignedWith2147483647 (c : Small3361Source) (b d : Bool) : Finset ℕ :=
  let base := ({2096893, 16777183, 2147483647, 1772129775937} : Finset ℕ)
  let with3361 := match c with
    | .absent => insert 3361 base
    | .prime14825182783 => insert 14825182783 base
    | .prime28194111487 => insert 28194111487 base
  let next := insert (if b then 45979404571 else 166783) with3361
  if d then insert 7414796863 next else next

private def assignedWith2147483647 (c : Small3361Source) (b : Bool) : Finset ℕ :=
  let base := ({3, 7, 13, 127, 163, 1303, 3301, 8191, 131071, 524287, 1048447, 4194271,
    33554167, 26407} : Finset ℕ)
  let with3361 := match c with
    | .absent => base
    | _ => insert 3361 base
  if b then insert 166783 with3361 else with3361

private def knownSuppliersWith2147483647 (c : Small3361Source) (b : Bool) : Finset ℕ :=
  let base := ({5, 13, 1303, 3301, 26407, 166783, 1048447, 2096893, 4194271, 16777183,
    33554167, 1772129775937} : Finset ℕ)
  let with3361 := match c with
    | .absent => base
    | .prime14825182783 => insert 14825182783 base
    | .prime28194111487 => insert 28194111487 base
  if b then insert 45979404571 with3361 else with3361

private def supplierMinimum (q : ℕ) : ℕ :=
  if q = 1772129775937 then 3544259551873
  else if q = 2147483647 then 28879360084855
  else if q = 16777183 then 225619556983
  else 60000000000

private def supplierProduct (c : Small3361Source) (b d : Bool) : ℚ :=
  ∏ q ∈ unassignedWith2147483647 c b d, ratio (supplierMinimum q)

private theorem supplierMinimum_pos (q : ℕ) : 1 < supplierMinimum q := by
  unfold supplierMinimum
  split <;> try decide
  split <;> try decide
  split <;> decide

set_option maxHeartbeats 6000000 in
private theorem numeric_cap (c : Small3361Source) (b d : Bool) :
    (1 + 1 / (2 : ℚ) ^ 61) *
      (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (∏ p ∈ enlarged2147483647Core c b d, (1 + 1 / (p : ℚ))) *
      (supplierProduct c b d * (1 + 31 / (10 : ℚ) ^ 13)) < 2 := by
  cases c <;> cases b <;> cases d <;>
    norm_num [enlarged2147483647Core, coreWith2147483647, sharedSourceCore, coreWith33554167,
      coreWith131071, supplierProduct, unassignedWith2147483647, supplierMinimum,
      ratio, Finset.prod_insert, Finset.prod_singleton]

set_option maxHeartbeats 6000000 in
/-- The divisor balance excludes each possible extension of the 2147483647
core by its small simple primes. -/
theorem impossible_enlarged_2147483647_core {m e : ℕ} {P : Finset ℕ}
    (c : Small3361Source) (b d : Bool) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : enlarged2147483647Core c b d ⊆ P)
    (hSmall : ∀ q ∈ smallSources2147483647, q ∈ P → q ∈ enlarged2147483647Core c b d) : False := by
  classical
  let S := enlarged2147483647Core c b d
  let R := P \ S
  have hBase := (base_subset_enlarged c b d).trans hCore
  have h214 := hBase (Finset.mem_insert_self 2147483647 sharedSourceCore)
  have hShared : sharedSourceCore ⊆ P := fun _ hr => hBase (Finset.mem_insert_of_mem hr)
  have hOldCore : coreWith131071 ⊆ P := by
    have hs : coreWith131071 ⊆ S := by cases c <;> cases b <;> cases d <;> decide
    exact hs.trans hCore
  have hRP (p : ℕ) (hp : p ∈ R) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have hROut (p : ℕ) (hp : p ∈ R) : p ∉ S := (Finset.mem_sdiff.mp hp).2
  have hRlarge (p : ℕ) (hp : p ∈ R) : 60000000000 ≤ p :=
    additional_prime_bound_after_2147483647 c b d hP E hm4 he hCore hSmall (hRP p hp) (hROut p hp)
  have hRlow (p : ℕ) (hp : p ∈ R) : 14825182783 ≤ p :=
    (show 14825182783 ≤ 60000000000 by decide).trans (hRlarge p hp)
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
  have hPartition : ∀ q ∈ S, q ∈ unassignedWith2147483647 c b d ∨ q ∈ assignedWith2147483647 c b ∨ q = 5 := by
    cases c <;> cases b <;> cases d <;> decide
  have hKnown : knownSuppliersWith2147483647 c b ⊆ S := by cases c <;> cases b <;> cases d <;> decide
  have hAssigned : ∀ q ∈ assignedWith2147483647 c b, ∃ v ∈ knownSuppliersWith2147483647 c b, q ∣ v + 1 := by
    cases c <;> cases b <;> cases d <;> decide
  have hAvail (p : ℕ) (hp : p ∈ L) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41)
      (hd : q ∣ p + 1) : q ∈ unassignedWith2147483647 c b d := by
    have hqS := (Finset.mem_insert.mp (hLF p hp q hq hq2 hd)).resolve_left hq41
    rcases hPartition q hqS with ha | hdq | rfl
    · exact ha
    · obtain ⟨v, hv, hvd⟩ := hAssigned q hdq
      have heq := F3 q hq hq2 (Finset.notMem_singleton.mpr hq41) p (hRP p (hLR hp))
        v (hCore (hKnown hv)) hd hvd
      exact (hROut p (hLR hp) (heq.symm ▸ hKnown hv)).elim
    · exact (h5no p (hRP p (hLR hp)) hd).elim
  let hasAvailableFactor := fun p : ℕ => ∃ q ∈ unassignedWith2147483647 c b d, q ∣ p + 1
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
  have hMixed : ∏ p ∈ U, ratio p ≤ supplierProduct c b d := by
    have hd (p : ℕ) (hp : p ∈ U) : ∃ q ∈ unassignedWith2147483647 c b d, q ∣ p + 1 :=
      (Finset.mem_filter.mp hp).2
    choose! f hf using hd
    have hFL (p : ℕ) (hp : p ∈ U) : p ∈ R := hLR (Finset.mem_filter.mp hp).1
    have hmin (p : ℕ) (hp : p ∈ U) : supplierMinimum (f p) ≤ p := by
      unfold supplierMinimum
      split
      · rename_i hq
        exact supplier_minimum_for_shared_source (hP p (hRP p (hFL p hp))).1
          (hP p (hRP p (hFL p hp))).2 (hq ▸ (hf p hp).2)
      split
      · rename_i hq
        exact supplier_bound_for_2147483647_with_2147483647 hP E hm4 hShared
          (hRP p (hFL p hp)) (hq ▸ (hf p hp).2)
      split
      · rename_i hq
        exact supplier_bound_for_16777183_with_2147483647 hP E hm4 he hShared h214
          (hRP p (hFL p hp)) (hq ▸ (hf p hp).2)
      · exact hRlarge p (hFL p hp)
    have hInj : Set.InjOn f U := by
      intro p hp q hq heq
      have hpU : p ∈ U := hp
      have hqU : q ∈ U := hq
      let qFactor := f p
      have hcMem : qFactor ∈ unassignedWith2147483647 c b d := (hf p hpU).1
      have hCS : unassignedWith2147483647 c b d ⊆ S := by cases c <;> cases b <;> cases d <;> decide
      have hcPrime := (hP qFactor (hCore (hCS hcMem))).1
      have hc2 := (hP qFactor (hCore (hCS hcMem))).2
      have hc41 : qFactor ∉ ({41} : Finset ℕ) := by
        have hcU : (41 : ℕ) ∉ unassignedWith2147483647 c b d := by cases c <;> cases b <;> cases d <;> decide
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
      _ ≤ supplierProduct c b d := Finset.prod_le_prod_of_subset_of_one_le
        (by intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            exact (hf p hp).1)
        (fun q _ => zero_le_one.trans (ratio_one_le (supplierMinimum_pos q)))
        (fun q _ _ => ratio_one_le (supplierMinimum_pos q))
  have hT0 : 0 ≤ ∏ p ∈ T, ratio p := Finset.prod_nonneg fun p hp =>
    B_nonneg (hP p (hRP p (hLR (Finset.mem_filter.mp hp).1))).1.one_lt.le
  have hSup0 : 0 ≤ supplierProduct c b d :=
    Finset.prod_nonneg fun q _ => zero_le_one.trans (ratio_one_le (supplierMinimum_pos q))
  have hProduct : ∏ p ∈ L, ratio p ≤ supplierProduct c b d * (1 + 31 / (10 : ℚ) ^ 13) := by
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
  exact (not_le_of_gt (numeric_cap c b d)) (hMain.trans hFinish)

/-- The common source cannot coexist with 2147483647 when the repeated
exponent is at least 32. -/
theorem impossible_2147483647_with_shared_source {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hShared : sharedSourceCore ⊆ P)
    (h214 : 2147483647 ∈ P) : False := by
  have hCore : coreWith2147483647 ⊆ P := Finset.insert_subset h214 hShared
  by_cases h148 : 14825182783 ∈ P
  · have h281 := incompatible_small_3361_sources_with_2147483647 hP E hCore h148
    by_cases h459 : 45979404571 ∈ P
    · by_cases h741 : 7414796863 ∈ P
      · refine impossible_enlarged_2147483647_core .prime14825182783 true true hP E hm4 he
          (Finset.insert_subset h741 (Finset.insert_subset h459 (Finset.insert_subset h148 hCore))) ?_
        intro q hq hqP
        simp only [smallSources2147483647, smallSourcesSharedPair, Finset.mem_insert,
          Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · decide
        · decide
        · exact (h281 hqP).elim
        · decide
      · refine impossible_enlarged_2147483647_core .prime14825182783 true false hP E hm4 he
          (Finset.insert_subset h459 (Finset.insert_subset h148 hCore)) ?_
        intro q hq hqP
        simp only [smallSources2147483647, smallSourcesSharedPair, Finset.mem_insert,
          Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact (h741 hqP).elim
        · decide
        · exact (h281 hqP).elim
        · decide
    · by_cases h741 : 7414796863 ∈ P
      · refine impossible_enlarged_2147483647_core .prime14825182783 false true hP E hm4 he
          (Finset.insert_subset h741 (Finset.insert_subset h148 hCore)) ?_
        intro q hq hqP
        simp only [smallSources2147483647, smallSourcesSharedPair, Finset.mem_insert,
          Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · decide
        · decide
        · exact (h281 hqP).elim
        · exact (h459 hqP).elim
      · refine impossible_enlarged_2147483647_core .prime14825182783 false false hP E hm4 he
          (Finset.insert_subset h148 hCore) ?_
        intro q hq hqP
        simp only [smallSources2147483647, smallSourcesSharedPair, Finset.mem_insert,
          Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact (h741 hqP).elim
        · decide
        · exact (h281 hqP).elim
        · exact (h459 hqP).elim
  · by_cases h281 : 28194111487 ∈ P
    · by_cases h459 : 45979404571 ∈ P
      · by_cases h741 : 7414796863 ∈ P
        · refine impossible_enlarged_2147483647_core .prime28194111487 true true hP E hm4 he
            (Finset.insert_subset h741 (Finset.insert_subset h459 (Finset.insert_subset h281 hCore))) ?_
          intro q hq hqP
          simp only [smallSources2147483647, smallSourcesSharedPair, Finset.mem_insert,
            Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · decide
          · exact (h148 hqP).elim
          · decide
          · decide
        · refine impossible_enlarged_2147483647_core .prime28194111487 true false hP E hm4 he
            (Finset.insert_subset h459 (Finset.insert_subset h281 hCore)) ?_
          intro q hq hqP
          simp only [smallSources2147483647, smallSourcesSharedPair, Finset.mem_insert,
            Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact (h741 hqP).elim
          · exact (h148 hqP).elim
          · decide
          · decide
      · by_cases h741 : 7414796863 ∈ P
        · refine impossible_enlarged_2147483647_core .prime28194111487 false true hP E hm4 he
            (Finset.insert_subset h741 (Finset.insert_subset h281 hCore)) ?_
          intro q hq hqP
          simp only [smallSources2147483647, smallSourcesSharedPair, Finset.mem_insert,
            Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · decide
          · exact (h148 hqP).elim
          · decide
          · exact (h459 hqP).elim
        · refine impossible_enlarged_2147483647_core .prime28194111487 false false hP E hm4 he
            (Finset.insert_subset h281 hCore) ?_
          intro q hq hqP
          simp only [smallSources2147483647, smallSourcesSharedPair, Finset.mem_insert,
            Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact (h741 hqP).elim
          · exact (h148 hqP).elim
          · decide
          · exact (h459 hqP).elim
    · by_cases h459 : 45979404571 ∈ P
      · by_cases h741 : 7414796863 ∈ P
        · refine impossible_enlarged_2147483647_core .absent true true hP E hm4 he
            (Finset.insert_subset h741 (Finset.insert_subset h459 hCore)) ?_
          intro q hq hqP
          simp only [smallSources2147483647, smallSourcesSharedPair, Finset.mem_insert,
            Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · decide
          · exact (h148 hqP).elim
          · exact (h281 hqP).elim
          · decide
        · refine impossible_enlarged_2147483647_core .absent true false hP E hm4 he
            (Finset.insert_subset h459 hCore) ?_
          intro q hq hqP
          simp only [smallSources2147483647, smallSourcesSharedPair, Finset.mem_insert,
            Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact (h741 hqP).elim
          · exact (h148 hqP).elim
          · exact (h281 hqP).elim
          · decide
      · by_cases h741 : 7414796863 ∈ P
        · refine impossible_enlarged_2147483647_core .absent false true hP E hm4 he
            (Finset.insert_subset h741 hCore) ?_
          intro q hq hqP
          simp only [smallSources2147483647, smallSourcesSharedPair, Finset.mem_insert,
            Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · decide
          · exact (h148 hqP).elim
          · exact (h281 hqP).elim
          · exact (h459 hqP).elim
        · refine impossible_enlarged_2147483647_core .absent false false hP E hm4 he
            hCore ?_
          intro q hq hqP
          simp only [smallSources2147483647, smallSourcesSharedPair, Finset.mem_insert,
            Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact (h741 hqP).elim
          · exact (h148 hqP).elim
          · exact (h281 hqP).elim
          · exact (h459 hqP).elim

/-- With the common simple source, the remaining forced simple divisor is 2751458011. -/
theorem requires_2751458011_with_shared_source {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hShared : sharedSourceCore ⊆ P) :
    2751458011 ∈ P := by
  rcases requires_2147483647_or_2751458011_with_shared_source hP E hm4 he hShared with h214 | h275
  · exact (impossible_2147483647_with_shared_source hP E hm4 he hShared h214).elim
  · exact h275

end OMA.Erdos1052Z41With26407
