import Erdos1052H2Z23BothExtensions

/-!
# Both extensions of the z = 23 core are required in large H2 cases

The lower bound for suppliers of 94207 reduces the product strictly below
two whenever 8191 or 8461 is absent.
-/

namespace OMA.Erdos1052Z23SingleExtensions

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen two_pow_of_no_odd_prime one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes additional_prime_bounds)
open OMA.Erdos1052Z23Suppliers
  (lower_bounds_for_simple_suppliers next_supplier_lower_bounds supplier_16921_eq_or_large supplier_94207_lower)
open OMA.Erdos1052Z23BothExtensions
  (mersenneExceptions leafExceptions leafTail mersenne_product_sharp zleaf_product_sharp)

private def b733 : ℚ := (734 / 733) * (775514 / 775512)
private def b16927 : ℚ := (16928 / 16927) * (71635064 / 71635062)
private def b823 : ℚ := (824 / 823) * (1685504 / 1685502)
private def b103 : ℚ := (104 / 103) * b823
private def b13 : ℚ := (14 / 13) * b103
private def b7 : ℚ := (8 / 7) * b13
private def b367 : ℚ := (368 / 367) * b733
private def b16381 : ℚ := (16382 / 16381) * (33548288 / 33548286)
private def b16921 : ℚ := (16922 / 16921) * (135368 / 135366)
private def b94207 : ℚ := (94208 / 94207) * (1507312 / 1507310)
private def b8191 (b : Bool) : ℚ := if b then (8192 / 8191) * b16381 else 1
private def b8461 (b : Bool) : ℚ := if b then 1 else (8462 / 8461) * b16921
private def b4231 (b : Bool) : ℚ := (4232 / 4231) * (if b then 135392 / 135390 else b8461 b)

private def weight (b : Bool) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
  if p = 13 then b13 else if p = 103 then b103 else if p = 31 ∨ p = 127 ∨ p = 1471 then 1 else
  if p = 367 then b367 else if p = 733 then b733 else if p = 4231 then b4231 b else if p = 823 then b823 else
  if p = 16927 then b16927 else if p = 8191 then b8191 b else if p = 8461 then b8461 b else
  if p = 16381 then b16381 else if p = 16921 then b16921 else
  if p = 94207 then b94207 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds (b : Bool) {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31)
    (h127 : p ≠ 127) (h1471 : p ≠ 1471)
    (h8191 : b = false → p ≠ 8191) (h8461 : b = true → p ≠ 8461) :
    1 + 1 / (p : ℚ) ≤ weight b p ∧ weight b p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p
    norm_num [weight]
  by_cases h5 : p = 5
  · subst p
    norm_num [weight]
  by_cases h7 : p = 7
  · subst p
    norm_num [weight, b7, b13, b103, b823]
  by_cases h13 : p = 13
  · subst p
    norm_num [weight, b13, b103, b823]
  by_cases h103 : p = 103
  · subst p
    norm_num [weight, b103, b823]
  by_cases h367 : p = 367
  · subst p
    norm_num [weight, b367, b733]
  by_cases h733 : p = 733
  · subst p
    norm_num [weight, b733]
  by_cases h4231 : p = 4231
  · subst p
    cases b <;> norm_num [weight, b4231, b8461, b16921]
  by_cases h823 : p = 823
  · subst p
    norm_num [weight, b823]
  by_cases h16927 : p = 16927
  · subst p
    norm_num [weight, b16927]
  by_cases h16381 : p = 16381
  · subst p
    norm_num [weight, b16381]
  by_cases h16921 : p = 16921
  · subst p
    norm_num [weight, b16921]

  by_cases he8191 : p = 8191
  · subst p
    cases b
    · exact (h8191 rfl rfl).elim
    · norm_num [weight, b8191, b16381]
  by_cases he8461 : p = 8461
  · subst p
    cases b
    · norm_num [weight, b8461, b16921]
    · exact (h8461 rfl rfl).elim
  by_cases h942 : p = 94207
  · subst p
    norm_num [weight, b94207]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h103,
    h31, h127, h1471, or_self, if_false, if_neg h367, if_neg h733, if_neg h4231,
    if_neg h823, if_neg h16927, if_neg he8191, if_neg he8461, if_neg h16381, if_neg h16921, if_neg h942]
  exact ⟨one_add_le_B hp, le_rfl⟩

private def mersenneCap (b : Bool) : ℚ :=
  (∏ p ∈ mersenneExceptions, weight b p) * (536870912 / 536870911)

private def leafCap (b : Bool) : ℚ := (∏ p ∈ leafExceptions, weight b p) * leafTail

private theorem cap_certificate (b : Bool) :
    (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 23 ^ 5 : ℕ) : ℚ) / ((23 ^ 5 : ℕ) : ℚ)) *
      (mersenneCap b * leafCap b) < 2 := by
  cases b <;> norm_num [mersenneCap, leafCap, mersenneExceptions, leafExceptions, Finset.prod_insert,
    Finset.prod_singleton, leafTail, weight, b7, b13, b103, b823, b367, b733, b4231,
    b8461, b8191, b16381, b16921, b16927, b94207]

set_option maxHeartbeats 1000000 in
private theorem excludes_missing_extension (b : Bool) {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e) (hS : largeCasePrimes ⊆ P)
    (hno : if b then 8461 ∉ P else 8191 ∉ P) : False := by
  classical
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hcut := (additional_prime_bounds hP E hS).1
  have hsmall {p : ℕ} (hpS : p ∉ largeCasePrimes) (hpLT : p < 3255) :
      p ∉ P := fun hp => (not_lt_of_ge (hcut p hp hpS)) hpLT
  have hn31 : 31 ∉ P := hsmall (by decide) (by decide)
  have hn127 : 127 ∉ P := hsmall (by decide) (by decide)
  have hn1471 : 1471 ∉ P := hsmall (by decide) (by decide)
  have hn8191 (hf : b = false) : 8191 ∉ P := by simpa [hf] using hno
  have hn8461 (ht : b = true) : 8461 ∉ P := by simpa [ht] using hno
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight b p ∧
      weight b p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds b (hP p hp).1.two_le
      (fun heq => hn31 (heq ▸ hp)) (fun heq => hn127 (heq ▸ hp))
      (fun heq => hn1471 (heq ▸ hp)) (fun hf heq => hn8191 hf (heq ▸ hp))
      (fun ht heq => hn8461 ht (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight b c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight b p ≤ weight b c := by
    intro p hp c hc hd _ hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 (hS (by decide)) hd (by decide)]
      norm_num [weight, b7]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by decide) (by decide) (by decide) p hp 103 (hS (by decide)) hd (by decide)]
      norm_num [weight, b13]
    by_cases h103 : c = 103
    · subst c
      rw [F3 103 (by norm_num) (by decide) (by decide) p hp 823 (hS (by decide)) hd (by decide)]
      norm_num [weight, b103]
    by_cases h367 : c = 367
    · subst c
      rw [F3 367 (by norm_num) (by decide) (by decide) p hp 733 (hS (by decide)) hd (by decide)]
      norm_num [weight, b367]
    by_cases h733 : c = 733
    · subst c
      have hfar := (lower_bounds_for_simple_suppliers hP E hm4 hS hp (by decide) hd).1 rfl
      exact far_step (c := 733) (N := 775513) (by decide) hfar hwp (by norm_num [weight, b733])
    by_cases h823 : c = 823
    · subst c
      have hfar := (lower_bounds_for_simple_suppliers hP E hm4 hS hp (by decide) hd).2.1 rfl
      exact far_step (c := 823) (N := 1685503) (by decide) hfar hwp (by norm_num [weight, b823])

    by_cases h16927 : c = 16927
    · subst c
      have hb := next_supplier_lower_bounds hP E hm4 hS hp (Or.inr rfl) hd
      have hfar : 71635063 ≤ p := by simpa using hb
      exact far_step (c := 16927) (N := 71635063) (by decide) hfar hwp (by norm_num [weight, b16927])
    by_cases h16381 : c = 16381
    · subst c
      have hb := next_supplier_lower_bounds hP E hm4 hS hp (Or.inl rfl) hd
      have hfar : 33548287 ≤ p := by simpa using hb
      exact far_step (c := 16381) (N := 33548287) (by decide) hfar hwp (by norm_num [weight, b16381])
    by_cases h16921 : c = 16921
    · subst c
      have hfar : 135367 ≤ p := by
        rcases supplier_16921_eq_or_large hP E hm4 hS hp hd with rfl | hbig
        · exact le_rfl
        · exact (by decide : 135367 ≤ 1082943).trans hbig
      exact far_step (c := 16921) (N := 135367) (by decide) hfar hwp (by norm_num [weight, b16921])
    by_cases h942 : c = 94207
    · subst c
      have hfar := supplier_94207_lower hP E hm4 hS hp hd
      exact far_step (c := 94207) (N := 1507311) (by decide) hfar hwp (by norm_num [weight, b94207])
    by_cases h4231 : c = 4231
    · subst c
      rcases (lower_bounds_for_simple_suppliers hP E hm4 hS hp (by decide) hd).2.2.1 rfl with rfl | hfar
      · cases b
        · norm_num [weight, b4231]
        · exact (hn8461 rfl hp).elim
      · exact far_step (c := 4231) (N := 135391) (by decide) hfar hwp
          (by cases b <;> norm_num [weight, b4231, b8461, b16921])
    by_cases h8191 : c = 8191
    · subst c
      cases b
      · exact (hn8191 rfl hc).elim
      · rcases (lower_bounds_for_simple_suppliers hP E hm4 hS hp (by decide) hd).2.2.2.1 rfl with rfl | hfar
        · norm_num [weight, b8191]
        · exact far_step (c := 8191) (N := 262111) (by decide) hfar hwp
            (by norm_num [weight, b8191, b16381])
    by_cases h8461 : c = 8461
    · subst c
      cases b
      · rcases (lower_bounds_for_simple_suppliers hP E hm4 hS hp (by decide) hd).2.2.2.2 rfl with rfl | hfar
        · norm_num [weight, b8461]
        · exact far_step (c := 8461) (N := 1083007) (by decide) hfar hwp
            (by norm_num [weight, b8461, b16921])
      · exact (hn8461 rfl hc).elim
    have h1471 : c ≠ 1471 := fun h => hn1471 (h ▸ hc)
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h127 : c ≠ 127 := fun h => hn127 (h ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h103, h31, h127, h367, h733, h1471, h4231,
      h823, h16927, h8191, h8461, h16381, h16921, h942])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight b) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight b x ∧ weight b x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    have hk : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨(le_add_of_nonneg_right hk).trans h1, h2⟩
  have hMD : ∀ x ∈ mersenneExceptions, 1 ≤ weight b x := by
    intro x hx
    simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases b <;> norm_num [weight, b7, b13, b103, b823, b8191, b16381]
  have hZD : ∀ x ∈ leafExceptions, 1 ≤ weight b x := by
    intro x hx
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases b <;> norm_num [weight, b367, b733, b4231, b8461, b16921, b16927, b94207]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 23 ∣ x + 1), weight b x ≤ mersenneCap b := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hxL, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      exact hβ x (Finset.mem_filter.mp hx).1
    · exact hMD
  have hZ : ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight b x ≤ leafCap b := by
    apply zleaf_product_sharp
    · intro x hx
      exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact ⟨hxz, hf x hxL⟩
    · intro x hx
      exact hβ x (Finset.mem_filter.mp hx).1
    · exact hZD
  have hM0 : 0 ≤ mersenneCap b :=
    mul_nonneg (Finset.prod_nonneg fun x hx => zero_le_one.trans (hMD x hx)) (by norm_num)
  have hZ0 : 0 ≤ leafCap b :=
    mul_nonneg (Finset.prod_nonneg fun x hx => zero_le_one.trans (hZD x hx)) (by norm_num [leafTail])
  have hX : ∏ x ∈ L, weight b x ≤ mersenneCap b * leafCap b := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 23 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hM0
  exact table_close (C := mersenneCap b) (Z := leafCap b) hm
    (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))) (by positivity)
    (kk_le (by decide : 1 ≤ (23 : ℕ)) (le_refl 23) he) hM0 hZ0 (le_refl _) (cap_certificate b)

/-- The branch with 8461 absent requires 94207. -/
theorem needs_94207_without_8461 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e) (hS : largeCasePrimes ⊆ P)
    (hno : 8461 ∉ P) : 94207 ∈ P := by
  exact (excludes_missing_extension true hP E hm4 hm he hS hno).elim

/-- The branch with 8191 absent requires 135367. -/
theorem needs_135367_without_8191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e) (hS : largeCasePrimes ⊆ P)
    (hno : 8191 ∉ P) : 135367 ∈ P := by
  exact (excludes_missing_extension false hP E hm4 hm he hS hno).elim

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Both extension primes divide every large H2 solution with repeated prime 23. -/
theorem both_extensions_divide_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) :
    8191 ∣ n ∧ 8461 ∣ n := by
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have memP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hp23 : p ≠ 23) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun ht => hp23 (Finset.mem_singleton.mp ht)⟩
  have h103 := (OMA.Erdos1052Z23.h2_z23_large_requires_103 h hS he h4 ha).1
  obtain ⟨h733, h367⟩ := OMA.Erdos1052Z23No733.divisors_of_large_h2 h hS he h4 ha
  have h823 := OMA.Erdos1052Z23Requires823.divisor_823_of_large_h2 h hS he h4 ha
  have h4231 := OMA.Erdos1052Z23Requires4231.divisor_4231_of_large_h2 h hS he h4 ha
  have h103P := memP 103 (by norm_num) (by decide) (by decide) h103
  have h823P := memP 823 (by norm_num) (by decide) (by decide) h823
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ n.factorization 23 → r ∈ ({23} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨h3P, h5P, _, _⟩ := setup5 hP hz (by decide) E h4
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13P := F1 13 (by decide) (by decide) (by decide) 103 h103P (by decide)
  have h7P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hCore : largeCasePrimes ⊆ P := by
    intro r hr
    simp only [largeCasePrimes, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3P
    · exact h5P
    · exact h7P
    · exact h13P
    · exact h103P
    · exact memP 367 (by norm_num) (by decide) (by decide) h367
    · exact memP 733 (by norm_num) (by decide) (by decide) h733
    · exact h823P
    · exact memP 4231 (by norm_num) (by decide) (by decide) h4231
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have he2 : 2 ≤ n.factorization 23 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 23).mpr rfl).2.2
  have he5 : 5 ≤ n.factorization 23 := by
    clear * - he he2
    omega
  have hm22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h8191 : 8191 ∈ P := by
    by_contra hn
    exact excludes_missing_extension false hP E h4 hm22 he5 hCore hn
  have h8461 : 8461 ∈ P := by
    by_contra hn
    exact excludes_missing_extension true hP E h4 hm22 he5 hCore hn
  exact ⟨dvd_of_mem 8191 h8191, dvd_of_mem 8461 h8461⟩

/-- The three next divisor alternatives in every large H2 case for 23. -/
theorem exactly_one_next_divisor_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) :
    (16381 ∣ n ∧ ¬ 16921 ∣ n ∧ ¬ 16927 ∣ n) ∨
    (16921 ∣ n ∧ ¬ 16381 ∣ n ∧ ¬ 16927 ∣ n) ∨
    (16927 ∣ n ∧ ¬ 16381 ∣ n ∧ ¬ 16921 ∣ n) := by
  obtain ⟨h8191, h8461⟩ := both_extensions_divide_of_large_h2 h hS he h4 ha
  exact OMA.Erdos1052Z23BothExtensions.exactly_one_next_divisor h hS he h4 ha h8191 h8461

/-- The two single-extension implications. -/
theorem single_extension_divisors_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) :
    (¬ 8461 ∣ n → 94207 ∣ n) ∧ (¬ 8191 ∣ n → 135367 ∣ n) := by
  obtain ⟨h8191, h8461⟩ := both_extensions_divide_of_large_h2 h hS he h4 ha
  exact ⟨fun hn => (hn h8461).elim, fun hn => (hn h8191).elim⟩

end OMA.Erdos1052Z23SingleExtensions
