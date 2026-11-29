import Erdos1052H2Z41LargePureLeafCap

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_nonneg two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 kk_le)
open private ratio from Erdos1052H2Z41With26407Cap

private def enlargedCore (has451104896503 : Bool) : Finset ℕ :=
  if has451104896503 then insert 451104896503 coreWith448141918207 else coreWith448141918207

private def unassignedFactors (has451104896503 : Bool) : Finset ℕ :=
  if has451104896503 then {26407, 2096893, 1073733343, 448141918207, 451104896503}
  else {3361, 26407, 16777183, 2096893, 1073733343, 448141918207}

private def assignedFactors (has451104896503 : Bool) : Finset ℕ :=
  let base := ({3, 7, 13, 127, 163, 1303, 3301, 8191, 131071, 166783, 524287,
    1048447, 4194271, 33554167} : Finset ℕ)
  if has451104896503 then insert 3361 (insert 16777183 base) else base

private def knownSuppliers (has451104896503 : Bool) : Finset ℕ :=
  let base := ({5, 13, 1303, 3301, 26407, 166783, 1048447, 2096893, 4194271, 16777183,
    33554167, 1073733343, 448141918207} : Finset ℕ)
  if has451104896503 then insert 451104896503 base else base

private def supplierMinimum (q : ℕ) : ℕ :=
  if q = 1073733343 then 35184094183423
  else if q = 448141918207 then 14340541382623
  else 1000000000000

private def supplierProduct (b : Bool) : ℚ := ∏ q ∈ unassignedFactors b, ratio (supplierMinimum q)

private theorem supplierMinimum_pos (q : ℕ) : 1 < supplierMinimum q := by
  unfold supplierMinimum
  split
  · decide
  split <;> decide

private theorem ratio_one_le {p : ℕ} (hp : 1 < p) : 1 ≤ ratio p := by
  unfold ratio
  have h : (1 : ℚ) < p := by exact_mod_cast hp
  rw [le_div_iff₀ (sub_pos.mpr h)]
  linarith

private theorem ratio_le_of_le {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) : ratio b ≤ ratio a := by
  unfold ratio
  have ha' : (1 : ℚ) < a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  have hb' : (1 : ℚ) < b := ha'.trans_le hab'
  rw [div_le_div_iff₀ (sub_pos.mpr hb') (sub_pos.mpr ha')]
  nlinarith

set_option maxHeartbeats 3000000 in
private theorem numeric_cap (b : Bool) :
    (1 + 1 / (2 : ℚ) ^ 61) *
      (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (∏ p ∈ enlargedCore b, (1 + 1 / (p : ℚ))) *
      (supplierProduct b * (1 + 31 / (10 : ℚ) ^ 13)) < 2 := by
  cases b <;> norm_num [enlargedCore, coreWith448141918207, coreWith1073733343,
    coreWith33554167, coreWith131071, supplierProduct, unassignedFactors, supplierMinimum,
    ratio, Finset.prod_insert, Finset.prod_singleton]

set_option maxHeartbeats 3000000 in
private theorem excludes_enlarged_core {m e : ℕ} {P : Finset ℕ} (b : Bool)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : enlargedCore b ⊆ P)
    (hMode : b = false → 451104896503 ∉ P) : False := by
  classical
  let S := enlargedCore b
  let R := P \ S
  have hBase : coreWith448141918207 ⊆ P := by
    cases b
    · exact hCore
    · exact fun _ hp => hCore (Finset.mem_insert_of_mem hp)
  have hBase107 : coreWith1073733343 ⊆ P := fun _ hp => hBase (Finset.mem_insert_of_mem hp)
  have hOldCore : coreWith131071 ⊆ P := by
    have hs : coreWith131071 ⊆ coreWith1073733343 := by decide
    exact hs.trans hBase107
  have hRP (p : ℕ) (hp : p ∈ R) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have hROut (p : ℕ) (hp : p ∈ R) : p ∉ S := (Finset.mem_sdiff.mp hp).2
  have hRlarge (p : ℕ) (hp : p ∈ R) : 1000000000000 ≤ p := by
    have hout : p ∉ coreWith448141918207 := by
      intro hin
      apply hROut p hp
      cases b
      · exact hin
      · exact Finset.mem_insert_of_mem hin
    refine (additional_prime_gap_with_448141918207 hP E hm4 hBase (hRP p hp) hout).resolve_left ?_
    intro hEq
    cases b
    · exact hMode rfl (hEq ▸ hRP p hp)
    · exact hROut p hp (hEq ▸ (by decide : 451104896503 ∈ enlargedCore true))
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
  have hPartition : ∀ q ∈ S, q ∈ unassignedFactors b ∨ q ∈ assignedFactors b ∨ q = 5 := by
    cases b <;> decide
  have hKnown : knownSuppliers b ⊆ S := by cases b <;> decide
  have hAssigned : ∀ q ∈ assignedFactors b, ∃ v ∈ knownSuppliers b, q ∣ v + 1 := by
    cases b <;> decide
  have hAvail (p : ℕ) (hp : p ∈ L) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41)
      (hd : q ∣ p + 1) : q ∈ unassignedFactors b := by
    have hqS := (Finset.mem_insert.mp (hLF p hp q hq hq2 hd)).resolve_left hq41
    rcases hPartition q hqS with ha | hdq | rfl
    · exact ha
    · obtain ⟨v, hv, hvd⟩ := hAssigned q hdq
      have heq := F3 q hq hq2 (Finset.notMem_singleton.mpr hq41) p (hRP p (hLR hp))
        v (hCore (hKnown hv)) hd hvd
      exact (hROut p (hLR hp) (heq.symm ▸ hKnown hv)).elim
    · exact (h5no p (hRP p (hLR hp)) hd).elim
  let hasAvailableFactor := fun p : ℕ => ∃ q ∈ unassignedFactors b, q ∣ p + 1
  let U := L.filter hasAvailableFactor
  let T := L.filter (fun p => ¬ hasAvailableFactor p)
  have hPure : ∏ p ∈ T, ratio p ≤ 1 + 31 / (10 : ℚ) ^ 13 := by
    apply large_pure_leaf_product_bound
    · exact fun p hp => (hP p (hRP p (hLR (Finset.mem_filter.mp hp).1))).1
    · exact fun p hp => hRlarge p (hLR (Finset.mem_filter.mp hp).1)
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
  have hMixed : ∏ p ∈ U, ratio p ≤ supplierProduct b := by
    have hd (p : ℕ) (hp : p ∈ U) : ∃ q ∈ unassignedFactors b, q ∣ p + 1 :=
      (Finset.mem_filter.mp hp).2
    choose! f hf using hd
    have hFL (p : ℕ) (hp : p ∈ U) : p ∈ R := hLR (Finset.mem_filter.mp hp).1
    have hmin (p : ℕ) (hp : p ∈ U) : supplierMinimum (f p) ≤ p := by
      unfold supplierMinimum
      split
      · rename_i hq
        exact supplier_bound_1073733343_in_core hP E hm4 hBase107
          (hRP p (hFL p hp)) (hq ▸ (hf p hp).2)
      split
      · rename_i hq
        exact supplier_bound_448141918207 (hP p (hRP p (hFL p hp))).1
          (hP p (hRP p (hFL p hp))).2 (hq ▸ (hf p hp).2)
      · exact hRlarge p (hFL p hp)
    have hInj : Set.InjOn f U := by
      intro p hp q hq heq
      have hpU : p ∈ U := hp
      have hqU : q ∈ U := hq
      let c := f p
      have hcMem : c ∈ unassignedFactors b := (hf p hpU).1
      have hCS : unassignedFactors b ⊆ S := by cases b <;> decide
      have hcPrime := (hP c (hCore (hCS hcMem))).1
      have hc2 := (hP c (hCore (hCS hcMem))).2
      have hc41 : c ∉ ({41} : Finset ℕ) := by
        have hcU : (41 : ℕ) ∉ unassignedFactors b := by cases b <;> decide
        intro hh
        exact hcU (Finset.mem_singleton.mp hh ▸ hcMem)
      have hqD : c ∣ q + 1 := by
        dsimp [c]
        rw [heq]
        exact (hf q hqU).2
      exact F3 c hcPrime hc2 hc41 p (hRP p (hFL p hpU)) q (hRP q (hFL q hqU))
        (hf p hpU).2 hqD
    calc
      ∏ p ∈ U, ratio p ≤ ∏ p ∈ U, ratio (supplierMinimum (f p)) :=
        Finset.prod_le_prod
          (fun p hp => B_nonneg (hP p (hRP p (hFL p hp))).1.one_lt.le)
          (fun p hp => ratio_le_of_le (supplierMinimum_pos (f p)) (hmin p hp))
      _ = ∏ q ∈ U.image f, ratio (supplierMinimum q) := (Finset.prod_image (f := fun q => ratio (supplierMinimum q)) hInj).symm
      _ ≤ supplierProduct b := Finset.prod_le_prod_of_subset_of_one_le
        (by intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            exact (hf p hp).1)
        (fun q _ => zero_le_one.trans (ratio_one_le (supplierMinimum_pos q)))
        (fun q _ _ => ratio_one_le (supplierMinimum_pos q))
  have hT0 : 0 ≤ ∏ p ∈ T, ratio p := Finset.prod_nonneg fun p hp =>
    B_nonneg (hP p (hRP p (hLR (Finset.mem_filter.mp hp).1))).1.one_lt.le
  have hSup0 : 0 ≤ supplierProduct b :=
    Finset.prod_nonneg fun q _ => zero_le_one.trans (ratio_one_le (supplierMinimum_pos q))
  have hProduct : ∏ p ∈ L, ratio p ≤ supplierProduct b * (1 + 31 / (10 : ℚ) ^ 13) := by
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
  exact (not_le_of_gt (numeric_cap b)) (hMain.trans hFinish)

/-- The large z = 41 case cannot contain the 1073733343 core and 448141918207. -/
theorem impossible_with_448141918207 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith448141918207 ⊆ P) : False := by
  by_cases h451 : 451104896503 ∈ P
  · exact excludes_enlarged_core true hP E hm4 he (Finset.insert_subset h451 hCore)
      (fun h => by cases h)
  · exact excludes_enlarged_core false hP E hm4 he hCore (fun _ => h451)

/-- The 1073733343 core excludes 448141918207. -/
theorem not_mem_448141918207_of_1073733343_core {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith1073733343 ⊆ P) :
    448141918207 ∉ P :=
  fun hp => impossible_with_448141918207 hP E hm4 he (Finset.insert_subset hp hCore)

/-- After the exclusion, just two candidates below 10^12 remain outside the core. -/
theorem additional_prime_gap_of_1073733343_core {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith1073733343 ⊆ P)
    (hp : p ∈ P) (hOut : p ∉ coreWith1073733343) :
    p = 451104896503 ∨ p = 699452210437 ∨ 1000000000000 ≤ p := by
  by_cases hlarge : 1000000000000 ≤ p
  · exact Or.inr (Or.inr hlarge)
  rcases additional_prime_cases_of_1073733343 hP E hm4 hCore hp hOut (by omega) with rfl | h | h
  · exact (not_mem_448141918207_of_1073733343_core hP E hm4 he hCore hp).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

end OMA.Erdos1052Z41With26407
