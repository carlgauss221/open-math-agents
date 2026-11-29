import Erdos1052H2FrontierCutoffs

namespace OMA.Erdos1052Z23Core16927

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (lower_kill setup5)
open OMA.Erdos1052Z83 (lower_prod_cutoff)

/-- The mandatory simple primes in the accepted branch containing 16927. -/
def core : Finset ℕ := {3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16927}

private theorem core_cutoff {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hC : core ⊆ P) {p : ℕ} (hp : p ∈ P) (hout : p ∉ core) : 127046 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / 127045) * ∏ r ∈ core, (1 + 1 / (r : ℚ)) := by
    norm_num [core, Finset.prod_insert, Finset.prod_singleton]
  exact Nat.succ_le_of_lt (lower_prod_cutoff hP (by norm_num) E hC hcut p hp hout)

/-- At most one simple prime outside the mandatory core is below 254091. -/
theorem small_additional_prime_unique {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hC : core ⊆ P)
    {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) (hpc : p ∉ core) (hqc : q ∉ core)
    (hpb : p < 254091) (hqb : q < 254091) : p = q := by
  by_contra hne
  let ratio (r : ℕ) : ℚ := 1 + 1 / (r : ℚ)
  have hratio (r : ℕ) (hr : r ∈ P) (hb : r < 254091) :
      ratio 254090 ≤ ratio r := by
    have hr0 : (0 : ℚ) < r := by exact_mod_cast (hP r hr).1.pos
    have hrb : (r : ℚ) ≤ 254090 := by exact_mod_cast (Nat.le_of_lt_succ hb)
    dsimp [ratio]
    linarith [one_div_le_one_div_of_le hr0 hrb]
  have hcut : (2 : ℚ) ≤ ratio 254090 * ratio 254090 * ∏ r ∈ core, ratio r := by
    norm_num [ratio, core, Finset.prod_insert, Finset.prod_singleton]
  have hC0 : 0 ≤ ∏ r ∈ core, ratio r := by
    exact Finset.prod_nonneg fun r _ => by dsimp [ratio]; positivity
  have hpq0 : 0 ≤ ratio p := by dsimp [ratio]; positivity
  have hp0 : 0 ≤ ratio 254090 := by norm_num [ratio]
  have hsub : insert p (insert q core) ⊆ P :=
    Finset.insert_subset hp (Finset.insert_subset hq hC)
  apply lower_kill hP (by norm_num : Nat.Prime 23) E hsub
  change (2 : ℚ) ≤ ∏ r ∈ insert p (insert q core), ratio r
  have hn : p ∉ insert q core := by simp [hne, hpc]
  rw [Finset.prod_insert hn, Finset.prod_insert hqc, ← mul_assoc]
  exact hcut.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (hratio p hp hpb) (hratio q hq hqb) hp0 hpq0) hC0)

private def availableOdd : Finset ℕ := {733, 823, 8191, 8461, 16927}
private def assignedOdd : Finset ℕ := {7, 13, 103, 367, 4231}

private def cofactor (i : Fin 6) : ℕ := ![1, 733, 823, 8191, 8461, 16927] i

private theorem checked_cofactors : ∀ D ∈ availableOdd.powerset,
    (∏ r ∈ D, r) ≤ 254090 → ∃ i : Fin 6, cofactor i = ∏ r ∈ D, r := by
  decide

private def compositenessFactors : List ℕ := [3, 5, 7, 11, 13, 19, 31]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked_primes : ∀ i : Fin 19, ∀ j : Fin 5, ∀ k : Fin 6,
    let p := 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactor k - 1
    0 < (i : ℕ) → 127046 ≤ p → p < 508181 →
      (compositenessFactors.all fun r => decide (¬ r ∣ p)) = true →
      p = 131071 ∨ p = 194671 ∨ p = 262111 := by
  decide

private theorem twice_le_succ_of_odd_divisor {p r : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (h2 : 2 ∣ p + 1) (hd : r ∣ p + 1) : 2 * r ≤ p + 1 := by
  obtain ⟨k, hk⟩ := hd
  have hrn2 : ¬ 2 ∣ r := by
    intro h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm
  have hk2 := (Nat.prime_two.dvd_mul.mp (hk ▸ h2)).resolve_left hrn2
  have hkpos : 0 < k := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hk
  have hmul := Nat.mul_le_mul_left r (Nat.le_of_dvd hkpos hk2)
  simpa only [hk, Nat.mul_comm] using hmul

private theorem candidate_of_factors_in_core {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hC : core ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ core) (hlo : 127046 ≤ p) (hhi : p < 508181)
    (hcore : ∀ r, r.Prime → r ≠ 2 → r ≠ 23 → r ∣ p + 1 → r ∈ core) :
    p = 131071 ∨ p = 194671 ∨ p = 262111 := by
  have h2 : 2 ∣ p + 1 := by
    have ho := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    omega
  have hpos : 0 < p + 1 := Nat.succ_pos p
  have hp1 : p + 1 ≠ 0 := Nat.ne_of_gt hpos
  have hz : Nat.Prime 23 := by norm_num
  have hctx : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hctx E
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm
  have h3no : ¬ 3 ∣ p + 1 := by
    intro hd
    have heq := h3src p hp hd
    omega
  have hgeometry : ∀ r ∈ core, r ∈ availableOdd ∨ r ∈ assignedOdd ∨ r = 3 ∨ r = 5 := by
    decide
  have hprovide : ∀ r ∈ assignedOdd, ∃ s ∈ core, r ∣ s + 1 := by decide
  let D := (p + 1).primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 23)
  have hD : D ⊆ availableOdd := by
    intro r hrD
    obtain ⟨hrF, hr2, hr23⟩ := Finset.mem_filter.mp hrD
    obtain ⟨hr, hd, _⟩ := Nat.mem_primeFactors.mp hrF
    have hrC := hcore r hr hr2 hr23 hd
    rcases hgeometry r hrC with hR | hR | rfl | rfl
    · exact hR
    · obtain ⟨s, hs, hsd⟩ := hprovide r hR
      have heq := F3 r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp s (hC hs) hd hsd
      exact (hout (heq ▸ hs)).elim
    · exact (h3no hd).elim
    · exact (h5no p hp hd).elim
  have hsub : (p + 1).primeFactors ⊆ insert 2 (insert 23 D) := by
    intro r hr
    by_cases h2r : r = 2
    · simp [h2r]
    by_cases h23r : r = 23
    · simp [h23r]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_filter.mpr ⟨hr, h2r, h23r⟩))))
  have heach : ∀ r ∈ D, (p + 1).factorization r = 1 := by
    intro r hr
    obtain ⟨hrF, hr2, hr23⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrP, hrD, _⟩ := Nat.mem_primeFactors.mp hrF
    have hge : 1 ≤ (p + 1).factorization r :=
      (hrP.pow_dvd_iff_le_factorization hp1).mp (by simpa using hrD)
    have hlt : (p + 1).factorization r < 2 := by
      by_contra! h
      exact F6 r hrP hr2 (Finset.notMem_singleton.mpr hr23) p hp
        (by simpa only [pow_two] using (hrP.pow_dvd_iff_le_factorization hp1).mpr h)
    omega
  have hprod : ∏ r ∈ insert 2 (insert 23 D), r ^ (p + 1).factorization r = p + 1 := by
    rw [← Finset.prod_subset hsub]
    · exact prod_primeFactors_pow_self hp1
    · intro r _ hr
      have h0 : (p + 1).factorization r = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa using hr
      rw [h0, pow_zero]
  have h2D : 2 ∉ insert 23 D := by simp [D]
  have h23D : 23 ∉ D := by simp [D]
  have hpow : ∏ r ∈ D, r ^ (p + 1).factorization r = ∏ r ∈ D, r := by
    apply Finset.prod_congr rfl
    intro r hr
    simp [heach r hr]
  rw [Finset.prod_insert h2D, Finset.prod_insert h23D, ← mul_assoc, hpow] at hprod
  have hi : 1 ≤ (p + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hp1).mp (by simpa using h2)
  have htwo : 2 ≤ 2 ^ (p + 1).factorization 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
  have h23ge : 1 ≤ 23 ^ (p + 1).factorization 23 := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have hbound : 2 * (∏ r ∈ D, r) ≤ p + 1 := by
    rw [← hprod]
    exact Nat.mul_le_mul (by simpa only [Nat.mul_one] using Nat.mul_le_mul htwo h23ge) le_rfl
  obtain ⟨k, hk⟩ := checked_cofactors D (Finset.mem_powerset.mpr hD) (by omega)
  have factor_exp_lt {r j : ℕ} (hr : r.Prime) (hlim : 508181 < r ^ j) :
      (p + 1).factorization r < j := by
    by_contra! hj
    have hdv := (hr.pow_dvd_iff_le_factorization hp1).mpr hj
    have hle := Nat.le_of_dvd hpos hdv
    omega
  let i : Fin 19 := ⟨(p + 1).factorization 2, factor_exp_lt Nat.prime_two (by decide)⟩
  let j : Fin 5 := ⟨(p + 1).factorization 23, factor_exp_lt hz (by decide)⟩
  have heq : 2 ^ (i : ℕ) * 23 ^ (j : ℕ) * cofactor k = p + 1 := by
    simpa only [i, j, hk] using hprod
  have hcheck := checked_primes i j k hi
  simp only [heq, Nat.add_sub_cancel] at hcheck
  apply hcheck hlo hhi
  apply List.all_eq_true.mpr
  intro r hr
  have hdata : r.Prime ∧ r ≤ 31 := by
    simp only [compositenessFactors, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact decide_eq_true (fun hd => (show r ≠ p by omega)
    ((Nat.prime_dvd_prime_iff_eq hdata.1 (hP p hp).1).mp hd))

private theorem odd_factors_in_core_below_twice_cutoff {m e cutoff : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hcut : ∀ r ∈ P, r ∉ core → cutoff ≤ r)
    {p : ℕ} (hp : p ∈ P) (hhi : p + 1 < 2 * cutoff) :
    ∀ r, r.Prime → r ≠ 2 → r ≠ 23 → r ∣ p + 1 → r ∈ core := by
  have h2 : 2 ∣ p + 1 := by
    have ho := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    omega
  have hz : Nat.Prime 23 := by norm_num
  have hctx : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  have close := (facts hP hctx E).1
  intro r hr hr2 hr23 hd
  by_contra hn
  have hrP := close r hr hr2 (Finset.notMem_singleton.mpr hr23) p hp hd
  have hrsmall := twice_le_succ_of_odd_divisor hr hr2 h2 hd
  have hrlarge := hcut r hrP hn
  omega

/-- The only simple primes outside the mandatory core below 254091. -/
theorem small_additional_prime_candidates {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hC : core ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ core) (hhi : p < 254091) :
    p = 131071 ∨ p = 194671 := by
  have hcut : ∀ r ∈ P, r ∉ core → 127046 ≤ r := fun _ hr hn => core_cutoff hP E hC hr hn
  rcases candidate_of_factors_in_core hP E hm hC hp hout (hcut p hp hout) (by omega)
      (odd_factors_in_core_below_twice_cutoff hP E hcut hp (by omega)) with heq | heq | heq
  · exact Or.inl heq
  · exact Or.inr heq
  · omega

/-- If neither smaller candidate occurs, the only additional simple prime
below 508181 is 262111. -/
theorem next_additional_prime_candidate {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hC : core ⊆ P) (h131 : 131071 ∉ P) (h194 : 194671 ∉ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ core) (hhi : p < 508181) : p = 262111 := by
  have hcut : ∀ r ∈ P, r ∉ core → 254091 ≤ r := by
    intro r hr hrc
    by_contra! hsmall
    rcases small_additional_prime_candidates hP E hm hC hr hrc hsmall with rfl | rfl
    · exact h131 hr
    · exact h194 hr
  rcases candidate_of_factors_in_core hP E hm hC hp hout (core_cutoff hP E hC hp hout) hhi
      (odd_factors_in_core_below_twice_cutoff hP E hcut hp (by omega)) with rfl | rfl | heq
  · exact (h131 hp).elim
  · exact (h194 hp).elim
  · exact heq

/-- In the accepted 16927 branch, any further odd prime below 254091,
apart from the repeated prime 23, is 131071 or 194671, which cannot coexist. -/
theorem small_divisors_of_solution {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (hm : padicValNat 2 n % 4 = 2) (hC : ∀ p ∈ core, p ∣ n) :
    (∀ p, p.Prime → p ≠ 2 → p ≠ 23 → p ∣ n → p ∉ core → p < 254091 →
      p = 131071 ∨ p = 194671) ∧ ¬ (131071 ∣ n ∧ 194671 ∣ n) := by
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have memP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h23 : p ≠ 23) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun ht => h23 (Finset.mem_singleton.mp ht)⟩
  have hdata : ∀ p ∈ core, p.Prime ∧ p ≠ 2 ∧ p ≠ 23 := by
    intro p hp
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  have hsub : core ⊆ P := fun _ hp =>
    memP _ (hdata _ hp).1 (hdata _ hp).2.1 (hdata _ hp).2.2 (hC _ hp)
  refine ⟨fun p hp h2 h23 hd hc hb =>
    small_additional_prime_candidates hP E hm hsub (memP p hp h2 h23 hd) hc hb, ?_⟩
  rintro ⟨h131, h194⟩
  have hp := memP 131071 (by norm_num) (by decide) (by decide) h131
  have hq := memP 194671 (by norm_num) (by decide) (by decide) h194
  exact (by decide : (131071 : ℕ) ≠ 194671)
    (small_additional_prime_unique hP E hsub hp hq (by decide) (by decide) (by decide) (by decide))

end OMA.Erdos1052Z23Core16927
