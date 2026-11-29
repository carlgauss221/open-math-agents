import Erdos1052H2Z41RequireDeepSourceWith5502883387

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_nonneg two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 kk_le)
open private ratio from Erdos1052H2Z41With26407Cap
open private even_supplier_multiplier cofactor_exponents_below from Erdos1052H2Z41LeafSources
open private pure_prime_large ratio_one_le ratio_le_of_le from Erdos1052H2Z41RequireDeepSourceWith5502883387

private def coreWith281 : Finset ℕ := coreWith5502883387And1420485343 true false
private def availableOdd : Finset ℕ := unassignedWith5502883387And1420485343 true false
private def assignedOdd : Finset ℕ :=
  {3, 7, 13, 127, 163, 1303, 3301, 8191, 131071, 524287, 1048447, 4194271, 33554167, 26407, 3361}
private def knownSuppliers : Finset ℕ :=
  {5, 13, 1303, 3301, 26407, 166783, 1048447, 2096893, 4194271, 16777183,
    33554167, 5502883387, 1420485343, 28194111487}

private def targetPrime : Fin 4 → ℕ := ![166783, 2096893, 28194111487, 1420485343]
private def multiplierCutoff : Fin 4 → ℕ := ![1343488, 166783, 178, 16384]

private def rowDivisors (a i : ℕ) : Array ℕ :=
  match a, i with
  | 0, 0 => #[5, 3, 5, 3]
  | 0, 1 => #[3, 3917, 3]
  | 0, 2 => #[7, 3, 7, 3]
  | 0, 3 => #[3, 773, 3, 13]
  | 0, 4 => #[5, 3, 5, 3]
  | 0, 5 => #[3, 13, 3]
  | 0, 6 => #[13, 3, 29201]
  | 0, 7 => #[3, 59, 3]
  | 0, 8 => #[5, 3, 5]
  | 0, 9 => #[3, 227, 3]
  | 0, 10 => #[971, 3]
  | 0, 11 => #[3, 431]
  | 0, 12 => #[5, 3]
  | 0, 13 => #[3, 137]
  | 0, 14 => #[7, 3]
  | 0, 15 => #[3]
  | 0, 16 => #[5]
  | 0, 17 => #[3]
  | 0, 18 => #[13]
  | 0, 19 => #[3]
  | 0, 20 => #[5]
  | 1, 0 => #[5, 3, 5, 3]
  | 1, 1 => #[3, 0, 3, 131]
  | 1, 2 => #[7, 3, 7]
  | 1, 3 => #[3, 103, 3]
  | 1, 4 => #[5, 3, 5]
  | 1, 5 => #[3, 13, 3]
  | 1, 6 => #[13, 3, 11]
  | 1, 7 => #[3, 73]
  | 1, 8 => #[5, 3]
  | 1, 9 => #[3, 11]
  | 1, 10 => #[21407, 3]
  | 1, 11 => #[3, 19]
  | 1, 12 => #[5]
  | 1, 13 => #[3]
  | 1, 14 => #[7]
  | 1, 15 => #[3]
  | 1, 16 => #[5]
  | 1, 17 => #[3]
  | 2, 0 => #[33563, 3]
  | 2, 1 => #[3, 103]
  | 2, 2 => #[5, 3]
  | 2, 3 => #[3]
  | 2, 4 => #[241]
  | 2, 5 => #[3]
  | 2, 6 => #[5]
  | 2, 7 => #[3]
  | 3, 0 => #[5, 3, 5]
  | 3, 1 => #[3, 163, 3]
  | 3, 2 => #[79, 3, 11]
  | 3, 3 => #[3, 277, 3]
  | 3, 4 => #[5, 3]
  | 3, 5 => #[3, 11]
  | 3, 6 => #[7, 3]
  | 3, 7 => #[3, 311]
  | 3, 8 => #[5, 3]
  | 3, 9 => #[3]
  | 3, 10 => #[71]
  | 3, 11 => #[3]
  | 3, 12 => #[5]
  | 3, 13 => #[3]
  | _, _ => #[]

private def checkedCell (a : Fin 4) (i : Fin 21) (j : Fin 4) : Bool :=
  let t := 2 ^ (i : ℕ) * 41 ^ (j : ℕ)
  let p := 2 * targetPrime a * t - 1
  let d := (rowDivisors a i).getD j 0
  if t < multiplierCutoff a ∧ p ≠ 45979404571 ∧ p ≠ 343890451 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

set_option maxRecDepth 16384 in
private theorem checked_rows (a : Fin 4) (i : Fin 21) :
    (List.finRange 4).all (fun j => checkedCell a i j) = true := by
  fin_cases a <;> fin_cases i <;> rfl

private theorem prime_in_table (a : Fin 4) (i : Fin 21) (j : Fin 4) {p t : ℕ}
    (hform : 2 ^ (i : ℕ) * 41 ^ (j : ℕ) = t) (ht : t < multiplierCutoff a)
    (hpEq : p = 2 * targetPrime a * t - 1) (hp : p.Prime) :
    p = 45979404571 ∨ p = 343890451 := by
  by_contra! hn
  have h := (List.all_eq_true.mp (checked_rows a i)) j (by simp)
  have hband : t < multiplierCutoff a ∧ p ≠ 45979404571 ∧ p ≠ 343890451 := ⟨ht, hn.1, hn.2⟩
  have hd : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors a i).getD j 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell, hform, ← hpEq, if_pos hband] using h
  obtain ⟨d, h1, h2, hdiv⟩ := hd
  exact Nat.not_prime_of_dvd_of_lt hdiv h1 h2 hp

private theorem outside_core_bound {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith281 ⊆ P) (hn459 : 45979404571 ∉ P)
    (hp : p ∈ P) (hout : p ∉ coreWith281) : 176092268383 ≤ p :=
  additional_prime_bound_with_5502883387_and_1420485343 true false hP E hm4 hCore
    (fun h => by cases h) (fun _ => hn459) hp hout

set_option maxHeartbeats 1200000 in
private theorem supplier_lower_bound {m e p : ℕ} {P : Finset ℕ} (a : Fin 4)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith281 ⊆ P) (hn459 : 45979404571 ∉ P)
    (hp : p ∈ P) (hd : targetPrime a ∣ p + 1) :
    2 * targetPrime a * multiplierCutoff a - 1 ≤ p := by
  by_contra! hsmall
  have hNo : ∀ r ∈ coreWith281, ¬ targetPrime a ∣ r + 1 := by fin_cases a <;> decide
  have hOut : p ∉ coreWith281 := fun h => hNo p h hd
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2
    (by fin_cases a <;> decide) hd
  have htSmall : t < multiplierCutoff a := by fin_cases a <;> norm_num [targetPrime, multiplierCutoff] at * <;> omega
  have hCap : multiplierCutoff a ≤ 1343488 := by fin_cases a <;> decide
  have hCut (r : ℕ) (hr : r ∈ P) (hout : r ∉ coreWith281) : 1343488 ≤ r :=
    (by decide : 1343488 ≤ 176092268383).trans (outside_core_bound hP E hm4 hCore hn459 hr hout)
  have hClass : ∀ r ∈ coreWith281, r < 1343488 →
      r ∈ ({166783} : Finset ℕ) ∨ r = 5 ∨ ∃ u ∈ coreWith281, r ∣ u + 1 := by decide
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hCore hCut hClass
    hp hOut ht htpos (htSmall.trans_le hCap)
  have hDnil : D = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    have heq := Finset.mem_singleton.mp (hD hr)
    subst r
    have hdD : 166783 ∣ t := by rw [hform]; exact (Finset.dvd_prod_of_mem (fun r => r) hr).mul_left _
    have hAlt : targetPrime a = 166783 ∨ multiplierCutoff a ≤ 166783 := by fin_cases a <;> decide
    rcases hAlt with hq | hb
    · have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
        fun c hc hd => Finset.mem_singleton.mpr
          ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
      obtain ⟨_, _, _, _, _, F6, _, _⟩ := facts hP hK E
      obtain ⟨k, hk⟩ := hdD
      have hs : 166783 * 166783 ∣ p + 1 := ⟨2*k, by rw [ht, hq, hk]; ring⟩
      exact F6 166783 (hP _ (hCore (by decide))).1 (by decide) (by decide) p hp hs
    · exact (not_le_of_gt (htSmall.trans_le hb)) (Nat.le_of_dvd htpos hdD)
  have hform' : 2 ^ i * 41 ^ j = t := by simpa [hDnil] using hform.symm
  have hshape : 2 ^ i * 41 ^ j < 1343488 := hform' ▸ htSmall.trans_le hCap
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 21) (l := 4) hshape (by decide) (by decide)
  have heq : p = 2 * targetPrime a * t - 1 := by rw [← ht, Nat.add_sub_cancel]
  rcases prime_in_table a ⟨i, hi⟩ ⟨j, hj⟩ hform' htSmall heq (hP p hp).1 with h | h
  · exact hn459 (h ▸ hp)
  · have hc := outside_core_bound hP E hm4 hCore hn459 (h ▸ hp) (by decide : 343890451 ∉ coreWith281)
    omega

private theorem supplier_bound_16777183_only281 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith281 ⊆ P) (hn459 : 45979404571 ∉ P)
    (hp : p ∈ P) (hd : 16777183 ∣ p + 1) : 3609912911743 ≤ p := by
  have hOld := (show coreWith131071 ⊆ coreWith281 by decide).trans hCore
  rcases supplier_gap_16777183_with_1048447 hP E hm4 hOld (hCore (by decide)) hp hd with ha | ⟨hb, hdiv⟩ | hc
  · have hb := outside_core_bound hP E hm4 hCore hn459 (ha ▸ hp) (by decide : 2751458011 ∉ coreWith281)
    omega
  · have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
      fun c hc hd => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
    obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
    have heq := F3 3361 (hP _ (hCore (by decide))).1 (by decide) (by decide) p hp
      28194111487 (hCore (by decide)) hdiv (by decide)
    omega
  · exact hc

private def supplierMinimum (q : ℕ) : ℕ :=
  if q = 16777183 then 3609912911743
  else if q = 166783 then 448141918207
  else if q = 2096893 then 699452210437
  else if q = 28194111487 then 10037103689371
  else if q = 1420485343 then 46546463719423
  else 176092268383

private def supplierProduct : ℚ := ∏ q ∈ availableOdd, ratio (supplierMinimum q)

private theorem supplierMinimum_pos (q : ℕ) : 1 < supplierMinimum q := by
  unfold supplierMinimum
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split <;> decide

set_option maxHeartbeats 3000000 in
private theorem numeric_cap :
    (1 + 1 / (2 : ℚ) ^ 61) *
      (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (∏ p ∈ coreWith281, (1 + 1 / (p : ℚ))) *
      (supplierProduct * (1 + 31 / (10 : ℚ) ^ 13)) < 2 := by
  norm_num [coreWith281, coreWith5502883387And1420485343,
    coreWith33554167, coreWith131071, supplierProduct, availableOdd, unassignedWith5502883387And1420485343, supplierMinimum,
    ratio, Finset.prod_insert, Finset.prod_singleton]

set_option maxHeartbeats 3000000 in
/-- The core with 28194111487 requires 45979404571. -/
theorem excludes_only_28194111487 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith281 ⊆ P)
    (hn459 : 45979404571 ∉ P) : False := by
  classical
  let S := coreWith281
  let R := P \ S
  have hOldCore : coreWith131071 ⊆ P := by
    have hs : coreWith131071 ⊆ coreWith281 := by decide
    exact hs.trans hCore
  have hRP (p : ℕ) (hp : p ∈ R) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have hROut (p : ℕ) (hp : p ∈ R) : p ∉ S := (Finset.mem_sdiff.mp hp).2
  have hRlarge (p : ℕ) (hp : p ∈ R) : 176092268383 ≤ p :=
    outside_core_bound hP E hm4 hCore hn459 (hRP p hp) (hROut p hp)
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
  have hPartition : ∀ q ∈ S, q ∈ availableOdd ∨ q ∈ assignedOdd ∨ q = 5 := by
    decide
  have hKnown : knownSuppliers ⊆ S := by decide
  have hAssigned : ∀ q ∈ assignedOdd, ∃ v ∈ knownSuppliers, q ∣ v + 1 := by
    decide
  have hAvail (p : ℕ) (hp : p ∈ L) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41)
      (hd : q ∣ p + 1) : q ∈ availableOdd := by
    have hqS := (Finset.mem_insert.mp (hLF p hp q hq hq2 hd)).resolve_left hq41
    rcases hPartition q hqS with ha | hdq | rfl
    · exact ha
    · obtain ⟨v, hv, hvd⟩ := hAssigned q hdq
      have heq := F3 q hq hq2 (Finset.notMem_singleton.mpr hq41) p (hRP p (hLR hp))
        v (hCore (hKnown hv)) hd hvd
      exact (hROut p (hLR hp) (heq.symm ▸ hKnown hv)).elim
    · exact (h5no p (hRP p (hLR hp)) hd).elim
  let hasAvailableFactor := fun p : ℕ => ∃ q ∈ availableOdd, q ∣ p + 1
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
      (hpE ▸ hRlarge p (hLR (Finset.mem_filter.mp hp).1))
  have hMixed : ∏ p ∈ U, ratio p ≤ supplierProduct := by
    have hd (p : ℕ) (hp : p ∈ U) : ∃ q ∈ availableOdd, q ∣ p + 1 :=
      (Finset.mem_filter.mp hp).2
    choose! f hf using hd
    have hFL (p : ℕ) (hp : p ∈ U) : p ∈ R := hLR (Finset.mem_filter.mp hp).1
    have hmin (p : ℕ) (hp : p ∈ U) : supplierMinimum (f p) ≤ p := by
      unfold supplierMinimum
      split
      · rename_i hq
        exact supplier_bound_16777183_only281 hP E hm4 hCore hn459 (hRP p (hFL p hp)) (hq ▸ (hf p hp).2)
      split
      · rename_i hq
        have hdiv : 166783 ∣ p + 1 := hq ▸ (hf p hp).2
        exact supplier_lower_bound 0 hP E hm4 hCore hn459 (hRP p (hFL p hp)) hdiv
      split
      · rename_i hq
        have hdiv : 2096893 ∣ p + 1 := hq ▸ (hf p hp).2
        exact supplier_lower_bound 1 hP E hm4 hCore hn459 (hRP p (hFL p hp)) hdiv
      split
      · rename_i hq
        have hdiv : 28194111487 ∣ p + 1 := hq ▸ (hf p hp).2
        exact supplier_lower_bound 2 hP E hm4 hCore hn459 (hRP p (hFL p hp)) hdiv
      split
      · rename_i hq
        have hdiv : 1420485343 ∣ p + 1 := hq ▸ (hf p hp).2
        exact supplier_lower_bound 3 hP E hm4 hCore hn459 (hRP p (hFL p hp)) hdiv
      · exact hRlarge p (hFL p hp)
    have hInj : Set.InjOn f U := by
      intro p hp q hq heq
      have hpU : p ∈ U := hp
      have hqU : q ∈ U := hq
      let qFactor := f p
      have hcMem : qFactor ∈ availableOdd := (hf p hpU).1
      have hCS : availableOdd ⊆ S := by decide
      have hcPrime := (hP qFactor (hCore (hCS hcMem))).1
      have hc2 := (hP qFactor (hCore (hCS hcMem))).2
      have hc41 : qFactor ∉ ({41} : Finset ℕ) := by
        have hcU : (41 : ℕ) ∉ availableOdd := by decide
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
      _ ≤ supplierProduct := Finset.prod_le_prod_of_subset_of_one_le
        (by intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            exact (hf p hp).1)
        (fun q _ => zero_le_one.trans (ratio_one_le (supplierMinimum_pos q)))
        (fun q _ _ => ratio_one_le (supplierMinimum_pos q))
  have hT0 : 0 ≤ ∏ p ∈ T, ratio p := Finset.prod_nonneg fun p hp =>
    B_nonneg (hP p (hRP p (hLR (Finset.mem_filter.mp hp).1))).1.one_lt.le
  have hSup0 : 0 ≤ supplierProduct :=
    Finset.prod_nonneg fun q _ => zero_le_one.trans (ratio_one_le (supplierMinimum_pos q))
  have hProduct : ∏ p ∈ L, ratio p ≤ supplierProduct * (1 + 31 / (10 : ℚ) ^ 13) := by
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
  exact (not_le_of_gt numeric_cap) (hMain.trans hFinish)

/-- The enlarged core with 5502883387 and 1420485343 requires the
small source 45979404571 of 166783. -/
theorem requires_45979404571_with_5502883387_and_1420485343 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e)
    (hCore : coreWith5502883387And1420485343 false false ⊆ P) :
    45979404571 ∈ P := by
  by_contra hn459
  have h281 := (requires_28194111487_or_45979404571 hP E hm4 he hCore).resolve_right hn459
  exact excludes_only_28194111487 hP E hm4 he (Finset.insert_subset h281 hCore) hn459

end OMA.Erdos1052Z41With26407
