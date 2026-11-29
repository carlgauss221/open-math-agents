import Erdos1052H2Z23With16927And194671

namespace OMA.Erdos1052Z23With16927And194671

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen two_pow_of_no_odd_prime one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 far_step table_close kk_le)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open OMA.Erdos1052Z23Suppliers
  (supplier_733_without_775513 next_supplier_lower_bounds supplier_194671_lower
    supplier_8461_next_cases supplier_1083007_lower supplier_1685503_sharp)
open OMA.Erdos1052Z23BothExtensions
  (mersenneExceptions leafExceptions leafTailThroughFive
    mersenne_product_sharp zleaf_product_through_five)

private def b733 : ℚ := (734 / 733) * (4315904 / 4315902)
private def b1685503 : ℚ := (1685504 / 1685503) * (862977536 / 862977534)
private def b823 : ℚ := (824 / 823) * b1685503
private def b103 : ℚ := (104 / 103) * b823
private def b13 : ℚ := (14 / 13) * b103
private def b7 : ℚ := (8 / 7) * b13
private def b367 : ℚ := (368 / 367) * b733
private def b16927 : ℚ := (16928 / 16927) * (71635064 / 71635062)
private def b8191 : ℚ := (8192 / 8191) * (122865000 / 122864998)
private def b194671 : ℚ := (194672 / 194671) * (6229472 / 6229470)
private def b1083007 : ℚ := (1083008 / 1083007) * (19494126 / 19494124)
private def b8461 : ℚ := (8462 / 8461) * b1083007
private def b4231 : ℚ := (4232 / 4231) * b8461

private def excluded : Finset ℕ :=
  {31, 127, 1471, 16381, 16921, 94207, 131071, 262111, 524287, 1083391}

private def weight (p : ℕ) : ℚ :=
  if p ∈ excluded then 1 else if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
  if p = 7 then b7 else if p = 13 then b13 else if p = 103 then b103 else
  if p = 367 then b367 else if p = 733 then b733 else if p = 823 then b823 else
  if p = 4231 then b4231 else if p = 8461 then b8461 else if p = 8191 then b8191 else
  if p = 16927 then b16927 else if p = 194671 then b194671 else
  if p = 1083007 then b1083007 else if p = 1685503 then b1685503 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (he : p ∉ excluded) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p
    norm_num [weight, excluded]
  by_cases h5 : p = 5
  · subst p
    norm_num [weight, excluded]
  by_cases h7 : p = 7
  · subst p
    norm_num [weight, excluded, b7, b13, b103, b823, b1685503]
  by_cases h13 : p = 13
  · subst p
    norm_num [weight, excluded, b13, b103, b823, b1685503]
  by_cases h103 : p = 103
  · subst p
    norm_num [weight, excluded, b103, b823, b1685503]
  by_cases h367 : p = 367
  · subst p
    norm_num [weight, excluded, b367, b733]
  by_cases h733 : p = 733
  · subst p
    norm_num [weight, excluded, b733]
  by_cases h823 : p = 823
  · subst p
    norm_num [weight, excluded, b823, b1685503]
  by_cases h4231 : p = 4231
  · subst p
    norm_num [weight, excluded, b4231, b8461, b1083007]
  by_cases h8461 : p = 8461
  · subst p
    norm_num [weight, excluded, b8461, b1083007]
  by_cases h8191 : p = 8191
  · subst p
    norm_num [weight, excluded, b8191, b16927]
  by_cases h16927 : p = 16927
  · subst p
    norm_num [weight, excluded, b16927]
  by_cases h194671 : p = 194671
  · subst p
    norm_num [weight, excluded, b194671]
  by_cases h1083007 : p = 1083007
  · subst p
    norm_num [weight, excluded, b1083007]
  by_cases h1685503 : p = 1685503
  · subst p
    norm_num [weight, excluded, b1685503]
  simp only [weight, if_neg he, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h103, if_neg h367, if_neg h733, if_neg h823, if_neg h4231, if_neg h8461, if_neg h8191, if_neg h16927, if_neg h194671, if_neg h1083007, if_neg h1685503]
  exact ⟨one_add_le_B hp, le_rfl⟩

private def mersenneCap : ℚ := (∏ p ∈ mersenneExceptions, weight p) * (536870912 / 536870911)
private def leafCap : ℚ := (∏ p ∈ leafExceptions, weight p) * leafTailThroughFive

private theorem cap_certificate :
    (1 + 1 / (2 : ℚ) ^ 46) * (((1 + 23 ^ 32 : ℕ) : ℚ) / ((23 ^ 32 : ℕ) : ℚ)) *
      (mersenneCap * leafCap) < 2 := by
  norm_num [mersenneCap, leafCap, mersenneExceptions, leafExceptions, Finset.prod_insert,
    Finset.prod_singleton, leafTailThroughFive, weight, excluded, b7, b13, b103, b823, b1685503, b367, b733, b4231,
    b8461, b8191, b16927, b194671, b1083007]

set_option maxHeartbeats 1800000 in
/-- A further small prime is required when both 16927 and 194671 occur. -/
theorem requires_one_of_four {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : core ⊆ P) :
    524287 ∈ P ∨ 1083391 ∈ P ∨ 775513 ∈ P ∨ 1048447 ∈ P := by
  classical
  by_contra! hn
  obtain ⟨hn524287, hn1083391, hn775513, hn1048447⟩ := hn
  have hS : largeCasePrimes ⊆ P := (by decide : largeCasePrimes ⊆ core).trans hCore
  have h8461P : 8461 ∈ P := hCore (by decide)
  have hm := exponent_ge_46 hP E hm4 hCore
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hcut := extra_prime_cutoff hP E hCore
  have hEx : ∀ p ∈ P, p ∉ excluded := by
    intro p hp hex
    simp only [excluded, Finset.mem_insert, Finset.mem_singleton] at hex
    rcases hex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : ¬ 365726 ≤ 31) (hcut 31 hp (by decide))
    · exact (by decide : ¬ 365726 ≤ 127) (hcut 127 hp (by decide))
    · exact (by decide : ¬ 365726 ≤ 1471) (hcut 1471 hp (by decide))
    · exact (by decide : ¬ 365726 ≤ 16381) (hcut 16381 hp (by decide))
    · exact (by decide : ¬ 365726 ≤ 16921) (hcut 16921 hp (by decide))
    · exact (by decide : ¬ 365726 ≤ 94207) (hcut 94207 hp (by decide))
    · exact (by decide : ¬ 365726 ≤ 131071) (hcut 131071 hp (by decide))
    · exact (by decide : ¬ 365726 ≤ 262111) (hcut 262111 hp (by decide))
    · exact hn524287 hp
    · exact hn1083391 hp
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le (hEx p hp)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd _ hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight, excluded]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 (hS (by decide)) hd (by decide)]
      norm_num [weight, excluded, b7]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by decide) (by decide) (by decide) p hp 103 (hS (by decide)) hd (by decide)]
      norm_num [weight, excluded, b13]
    by_cases h103 : c = 103
    · subst c
      rw [F3 103 (by norm_num) (by decide) (by decide) p hp 823 (hS (by decide)) hd (by decide)]
      norm_num [weight, excluded, b103]
    by_cases h367 : c = 367
    · subst c
      rw [F3 367 (by norm_num) (by decide) (by decide) p hp 733 (hS (by decide)) hd (by decide)]
      norm_num [weight, excluded, b367]
    by_cases h733 : c = 733
    · subst c
      have hfar := supplier_733_without_775513 hP E hm4 hS hp hn775513 hd
      exact far_step (c := 733) (N := 4315903) (by decide) hfar hwp (by norm_num [weight, excluded, b733])
    by_cases h823 : c = 823
    · subst c
      rcases supplier_823_sharp hP E hm4 hCore hp hd with rfl | hfar
      · norm_num [weight, excluded, b823, b1685503]
      · exact far_step (c := 823) (N := 4826071) (by decide) hfar hwp
          (by norm_num [weight, excluded, b823, b1685503])
    by_cases h1685503 : c = 1685503
    · subst c
      have hfar := supplier_1685503_sharp hP E hm4 hS hp hd
      exact far_step (c := 1685503) (N := 862977535) (by decide) hfar hwp
        (by norm_num [weight, excluded, b1685503])
    by_cases h4231 : c = 4231
    · subst c
      rw [F3 4231 (by norm_num) (by decide) (by decide) p hp 8461 h8461P hd (by decide)]
      norm_num [weight, excluded, b4231]
    by_cases h8191 : c = 8191
    · subst c
      have hfar := (supplier_8191_very_large hP E hm4 hCore hp hd).resolve_left (fun hpEq => hn1048447 (hpEq ▸ hp))
      exact far_step (c := 8191) (N := 122864999) (by decide) hfar hwp
        (by norm_num [weight, excluded, b8191])
    by_cases h8461 : c = 8461
    · subst c
      rcases supplier_8461_next_cases hP E hm4 hS hp hd with rfl | rfl | hfar
      · exact (hEx 16921 hp (by decide)).elim
      · norm_num [weight, excluded, b8461]
      · exact far_step (c := 8461) (N := 3113647) (by decide) hfar hwp
          (by norm_num [weight, excluded, b8461, b1083007])
    by_cases h16927 : c = 16927
    · subst c
      have hlow := next_supplier_lower_bounds hP E hm4 hS hp (Or.inr rfl) hd
      exact far_step (c := 16927) (N := 71635063) (by decide) (by simpa using hlow) hwp
        (by norm_num [weight, excluded, b16927])
    by_cases h194671 : c = 194671
    · subst c
      have hlow := supplier_194671_lower hP E hm4 hS hp hd
      exact far_step (c := 194671) (N := 6229471) (by decide) hlow hwp
        (by norm_num [weight, excluded, b194671])
    by_cases h1083007 : c = 1083007
    · subst c
      have hlow := supplier_1083007_lower (hP p hp).1 (hP p hp).2 hd
      exact far_step (c := 1083007) (N := 19494125) (by decide) hlow hwp (by norm_num [weight, excluded, b1083007])
    exact (hne (by simp [weight, hEx c hc, h3, h5, h7, h13, h103, h367, h733,
      h823, h4231, h8461, h8191, h16927, h194671, h1083007, h1685503])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    have hk : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨(le_add_of_nonneg_right hk).trans h1, h2⟩
  have hMD : ∀ x ∈ mersenneExceptions, 1 ≤ weight x := by
    intro x hx
    simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [weight, excluded, b7, b13, b103, b823, b1685503, b8191, b16927]
  have hZD : ∀ x ∈ leafExceptions, 1 ≤ weight x := by
    intro x hx
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [weight, excluded, b367, b733, b4231, b8461, b1083007, b16927, b194671]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 23 ∣ x + 1), weight x ≤ mersenneCap := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hxL, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      exact hβ x (Finset.mem_filter.mp hx).1
    · exact hMD
  have hZ : ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight x ≤ leafCap := by
    apply zleaf_product_through_five
    · intro x hx
      exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact ⟨hxz, hf x hxL⟩
    · intro x hx
      exact hβ x (Finset.mem_filter.mp hx).1
    · exact hZD
  have hM0 : 0 ≤ mersenneCap :=
    mul_nonneg (Finset.prod_nonneg fun x hx => zero_le_one.trans (hMD x hx)) (by norm_num)
  have hZ0 : 0 ≤ leafCap :=
    mul_nonneg (Finset.prod_nonneg fun x hx => zero_le_one.trans (hZD x hx)) (by norm_num [leafTailThroughFive])
  have hX : ∏ x ∈ L, weight x ≤ mersenneCap * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 23 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hM0
  exact table_close (C := mersenneCap) (Z := leafCap) hm
    (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))) (by positivity)
    (kk_le (by decide : 1 ≤ (23 : ℕ)) (le_refl 23) he) hM0 hZ0 (le_refl _) cap_certificate

/-- A further small prime is required when both 16927 and 194671 occur. -/
theorem requires_further_divisor {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : core ⊆ P) :
    524287 ∈ P ∨ 1083391 ∈ P ∨ 775513 ∈ P ∨ 1048447 ∈ P ∨ 1685503 ∈ P := by
  exact Or.imp id (Or.imp id (Or.imp id Or.inl)) (requires_one_of_four hP E hm4 he hCore)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- In a large solution containing 16927 and 194671, one of four additional divisors occurs. -/
theorem further_four_divisors_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16927 : 16927 ∣ n) (h194671 : 194671 ∣ n) :
    524287 ∣ n ∨ 1083391 ∣ n ∨ 775513 ∣ n ∨ 1048447 ∣ n := by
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
  have he32 : 32 ≤ n.factorization 23 := by
    clear * - he he2
    omega
  obtain ⟨h8191, h8461⟩ := OMA.Erdos1052Z23SingleExtensions.both_extensions_divide_of_large_h2 h hS he h4 ha
  have hBigCore : core ⊆ P :=
    Finset.insert_subset (memP 194671 (by norm_num) (by decide) (by decide) h194671)
      (Finset.insert_subset (memP 16927 (by norm_num) (by decide) (by decide) h16927)
        (Finset.insert_subset (memP 8191 (by norm_num) (by decide) (by decide) h8191)
          (Finset.insert_subset (memP 8461 (by norm_num) (by decide) (by decide) h8461) hCore)))
  rcases requires_one_of_four hP E h4 he32 hBigCore with h | h | h | h
  · exact Or.inl (dvd_of_mem _ h)
  · exact Or.inr (Or.inl (dvd_of_mem _ h))
  · exact Or.inr (Or.inr (Or.inl (dvd_of_mem _ h)))
  · exact Or.inr (Or.inr (Or.inr (dvd_of_mem _ h)))

/-- In a large solution containing 16927 and 194671, one of five additional divisors occurs. -/
theorem further_divisors_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16927 : 16927 ∣ n) (h194671 : 194671 ∣ n) :
    524287 ∣ n ∨ 1083391 ∣ n ∨ 775513 ∣ n ∨ 1048447 ∣ n ∨ 1685503 ∣ n := by
  exact Or.imp id (Or.imp id (Or.imp id Or.inl))
    (further_four_divisors_of_large_h2 h hS he h4 ha h16927 h194671)

end OMA.Erdos1052Z23With16927And194671
