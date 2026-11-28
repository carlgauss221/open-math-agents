import Erdos1052H2Z229

/- Additional bounds for the H2 branch of Erdős 1052 from reduction 33850.
Build the sibling Erdos1052H2Z229.lean module first using the pinned Mathlib,
then include the directory containing its olean file in LEAN_PATH. -/

namespace OMA.Erdos1052Z137

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen mersenne_bound two_pow_of_no_odd_prime one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 kill_7_13_103_127 nx7 nx13 nx103 nx127 far_step kept_parent_form
    far_of_small zleaves_two table_close kk_le)

private def b823 : ℚ := (824 / 823) * (49380 / 49378)
private def b103 : ℚ := (104 / 103) * b823
private def b127 : ℚ := (128 / 127) * (4064 / 4062)
private def z137LeafBound : ℚ :=
  (137 ^ 2 / (137 ^ 2 - 3)) * ((548 / 546) * ((1000001 / 999999) * (17536 / 17534)))

private noncomputable def b13 (P : Finset ℕ) : ℚ := by
  classical
  exact if 103 ∈ P then (14 / 13) * b103 else (14 / 13) * (884 / 882)

private noncomputable def b7 (P : Finset ℕ) : ℚ := by
  classical
  exact if 13 ∈ P then (8 / 7) * b13 P else (8 / 7) * (182 / 180)

private noncomputable def weight (P : Finset ℕ) (p : ℕ) : ℚ := by
  classical
  exact if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 P else
    if p = 13 then b13 P else if p = 31 then (if 31 ∈ P then 16 / 15 else 1) else
    if p = 103 then b103 else if p = 127 then (if 127 ∈ P then b127 else 1) else
    if p = 823 then b823 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight P p ∧
      weight P p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  classical
  intro p hp
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p
    by_cases h13 : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
      norm_num [weight, b7, b13, b103, b823, h13, h103]
  by_cases h13 : p = 13
  · subst p
    by_cases h103 : 103 ∈ P <;> norm_num [weight, b13, b103, b823, h103]
  by_cases h31 : p = 31
  · subst p; norm_num [weight, hp]
  by_cases h103 : p = 103
  · subst p; norm_num [weight, b103, b823]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127, hp]
  by_cases h823 : p = 823
  · subst p; norm_num [weight, b823]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h103, if_neg h127, if_neg h823]
  exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩

private theorem parent103 {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 103 ∣ p + 1)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({137} : Finset ℕ) →
      c ∣ p + 1 → 103 ≤ c) : p = 823 ∨ 1647 ≤ p := by
  have hsmall := nx103 (z := 137) (by decide) hp hd hl
  by_contra h
  push Not at h
  obtain ⟨q, hq⟩ := hd
  have hqlo : 8 ≤ q := by omega
  have hqhi : q ≤ 15 := by omega
  have he : p = 103 * q - 1 := by omega
  rw [he] at hp hodd
  interval_cases q <;> first | omega | (norm_num at hp; done)

private theorem fixed_parent_lower {p c N : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hl : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({137} : Finset ℕ) → t ∣ p + 1 → c ≤ t)
    (hN : N + 1 ≤ 2 * c * (c + 1))
    (hfar : ∀ i j : ℕ, (c * (2 ^ i * 137 ^ j) - 1).Prime → N ≤ c * (2 ^ i * 137 ^ j) - 1) :
    N ≤ p := by
  rcases kept_parent_form (z := 137) hc hc2 hd hsq hodd hl with ⟨i, j, hij⟩ | hbig
  · have he : p = c * (2 ^ i * 137 ^ j) - 1 := by omega
    rw [he]
    exact hfar i j (he ▸ hp)
  · omega

private theorem far823 :
    ∀ i j : ℕ, (823 * (2 ^ i * 137 ^ j) - 1).Prime → 49379 ≤ 823 * (2 ^ i * 137 ^ j) - 1 := by
  apply far_of_small (i0 := 6) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

/-- The balance for the repeated prime 137 and the H2 residue of the 2-exponent
cannot hold at a 2-exponent of 22 or more. -/
theorem excludes_large_balance_z137 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 137 ∉ P)
    (E : (2 ^ m + 1) * (1 + 137 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 137 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : False := by
  classical
  have hz : Nat.Prime 137 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 137 ^ e → c ∈ ({137} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({137} : Finset ℕ) := by
    intro c hc h
    rw [Finset.mem_singleton.mp h] at hc
    exact hzP hc
  have hBd := weight_bounds hP
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({137} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight P c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * weight P p ≤ weight P c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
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
      rcases nx7 (z := 137) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · simp [weight, b7, hp]
        <;> norm_num
      · refine far_step (c := 7) (N := 181) (by decide) hfar hwp ?_
        by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
          norm_num [weight, b7, b13, b103, b823, hin, h103]
    by_cases h13 : c = 13
    · subst c
      rcases nx13 (z := 137) (by decide) hpp hd
        (F6 13 (by decide) (by decide) (hcz 13 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b13, hp]
      · refine far_step (c := 13) (N := 883) (by decide) hfar hwp ?_
        by_cases hin : 103 ∈ P <;> norm_num [weight, b13, b103, b823, hin]
    by_cases h31 : c = 31
    · subst c
      exact (hne (by norm_num [weight, hc])).elim
    by_cases h103 : c = 103
    · subst c
      rcases parent103 hpp hodd hd hl with rfl | hfar
      · norm_num [weight, b103]
      · exact far_step (c := 103) (N := 1647) (by decide) hfar hwp
          (by norm_num [weight, b103, b823])
    by_cases h127 : c = 127
    · subst c
      exact far_step (c := 127) (N := 4063) (by decide)
        (nx127 (z := 137) (by decide) hpp hd hl) hwp (by norm_num [weight, b127, hc])
    by_cases h823 : c = 823
    · subst c
      have hfar := fixed_parent_lower hpp hodd (by norm_num : Nat.Prime 823) (by decide) hd
        (F6 823 (by norm_num) (by decide) (hcz 823 hc) p hp) hl (by decide) far823
      exact far_step (c := 823) (N := 49379) (by decide) hfar hwp (by norm_num [weight, b823])
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h103, h127, h823])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight P) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 137 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight P x ∧
      weight P x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight P 3 * weight P 7 * weight P 31 * weight P 127) * (2048 / 2047)
  have h31 : 1 ≤ weight P 31 := by by_cases hin : 31 ∈ P <;> norm_num [weight, hin]
  have h127 : 1 ≤ weight P 127 := by by_cases hin : 127 ∈ P <;> norm_num [weight, b127, hin]
  have h7 : 1 ≤ weight P 7 := by
    by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
      norm_num [weight, b7, b13, b103, b823, hin, h103]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 137 ∣ x + 1), weight P x ≤ C := by
    apply mersenne_bound
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hleaf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨lt_of_lt_of_le zero_lt_one h1, h2⟩
    · exact ⟨by norm_num [weight], h7, h31, h127⟩
  have hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → (2 ^ k * 137 - 1).Prime →
      2 ^ k * 137 - 1 = 547 ∨ 2 ^ k * 137 - 1 = 1000000 := by
    intro k hk1 hk7 hp
    interval_cases k <;> first | (left; decide) | (norm_num at hp; done)
  have hZ : ∏ x ∈ L.filter (fun x => 137 ∣ x + 1), weight P x ≤ z137LeafBound := by
    refine (Finset.prod_le_prod
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx => (hβ x (Finset.mem_filter.mp hx).1).2)).trans ?_
    have h := zleaves_two (z := 137) (s := 7) (q0 := 547) (q1 := 1000000)
      (by norm_num) (by decide) (by decide) (by decide) hsmall hL hleaf
    norm_num [z137LeafBound] at h ⊢
    exact h
  have hC0 : 0 ≤ C := by
    unfold C
    have h3zero : (0 : ℚ) ≤ weight P 3 := by norm_num [weight]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h3zero (zero_le_one.trans h7))
      (zero_le_one.trans h31)) (zero_le_one.trans h127)) (by norm_num)
  have hX : ∏ x ∈ L, weight P x ≤ C * z137LeafBound := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 137 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 137 ^ 3 : ℕ) : ℚ) / ((137 ^ 3 : ℕ) : ℚ)) *
      (C * z137LeafBound) < 2 := by
    by_cases h13 : 13 ∈ P
    · have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
      have hn31 : 31 ∉ P := fun h => kill_7_13_31 hP hz E h3P h5P h7P h13 h
      by_cases h103 : 103 ∈ P
      · have hn127 : 127 ∉ P := fun h => kill_7_13_103_127 hP hz E h3P h5P h7P h13 h103 h
        norm_num [C, weight, b7, b13, b103, b823, z137LeafBound, h13, hn31, h103, hn127]
      · by_cases hin : 127 ∈ P <;>
          norm_num [C, weight, b7, b13, b127, z137LeafBound, h13, hn31, h103, hin]
    · by_cases hin31 : 31 ∈ P <;> by_cases hin127 : 127 ∈ P <;>
        norm_num [C, weight, b7, b127, z137LeafBound, h13, hin31, hin127]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (137 : ℕ)) (le_refl 137) he)
    hC0 (by norm_num [z137LeafBound]) (le_refl z137LeafBound) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The z=137 branch of H2 is bounded by 21. -/
theorem h2_z137_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 137)
    (he : n.factorization 137 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 137 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 137 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 137 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 137).mpr rfl).2.2
  have hzP : 137 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({137} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 137)
  exact excludes_large_balance_z137 hP hzP E h4 (by omega) (by omega)

end OMA.Erdos1052Z137

namespace OMA.Erdos1052Z173

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen mersenne_bound two_pow_of_no_odd_prime one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 kill_7_13_103_127 nx7 nx13 nx103 nx127 far_step kept_parent_form
    far_of_small zleaves_two table_close kk_le)

private def b823 : ℚ := (824 / 823) * (49380 / 49378)
private def b103 : ℚ := (104 / 103) * b823
private def b127 : ℚ := (128 / 127) * (4064 / 4062)
private def z173LeafBound : ℚ :=
  (173 ^ 2 / (173 ^ 2 - 3)) * ((692 / 690) * ((2768 / 2766) * (5536 / 5534)))

private noncomputable def b13 (P : Finset ℕ) : ℚ := by
  classical
  exact if 103 ∈ P then (14 / 13) * b103 else (14 / 13) * (884 / 882)

private noncomputable def b7 (P : Finset ℕ) : ℚ := by
  classical
  exact if 13 ∈ P then (8 / 7) * b13 P else (8 / 7) * (182 / 180)

private noncomputable def weight (P : Finset ℕ) (p : ℕ) : ℚ := by
  classical
  exact if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 P else
    if p = 13 then b13 P else if p = 31 then (if 31 ∈ P then 16 / 15 else 1) else
    if p = 103 then b103 else if p = 127 then (if 127 ∈ P then b127 else 1) else
    if p = 823 then b823 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight P p ∧
      weight P p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  classical
  intro p hp
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p
    by_cases h13 : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
      norm_num [weight, b7, b13, b103, b823, h13, h103]
  by_cases h13 : p = 13
  · subst p
    by_cases h103 : 103 ∈ P <;> norm_num [weight, b13, b103, b823, h103]
  by_cases h31 : p = 31
  · subst p; norm_num [weight, hp]
  by_cases h103 : p = 103
  · subst p; norm_num [weight, b103, b823]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127, hp]
  by_cases h823 : p = 823
  · subst p; norm_num [weight, b823]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h103, if_neg h127, if_neg h823]
  exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩

private theorem parent103 {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 103 ∣ p + 1)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({173} : Finset ℕ) →
      c ∣ p + 1 → 103 ≤ c) : p = 823 ∨ 1647 ≤ p := by
  have hsmall := nx103 (z := 173) (by decide) hp hd hl
  by_contra h
  push Not at h
  obtain ⟨q, hq⟩ := hd
  have hqlo : 8 ≤ q := by omega
  have hqhi : q ≤ 15 := by omega
  have he : p = 103 * q - 1 := by omega
  rw [he] at hp hodd
  interval_cases q <;> first | omega | (norm_num at hp; done)

private theorem fixed_parent_lower {p c N : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hl : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({173} : Finset ℕ) → t ∣ p + 1 → c ≤ t)
    (hN : N + 1 ≤ 2 * c * (c + 1))
    (hfar : ∀ i j : ℕ, (c * (2 ^ i * 173 ^ j) - 1).Prime → N ≤ c * (2 ^ i * 173 ^ j) - 1) :
    N ≤ p := by
  rcases kept_parent_form (z := 173) hc hc2 hd hsq hodd hl with ⟨i, j, hij⟩ | hbig
  · have he : p = c * (2 ^ i * 173 ^ j) - 1 := by omega
    rw [he]
    exact hfar i j (he ▸ hp)
  · omega

private theorem far823 :
    ∀ i j : ℕ, (823 * (2 ^ i * 173 ^ j) - 1).Prime → 49379 ≤ 823 * (2 ^ i * 173 ^ j) - 1 := by
  apply far_of_small (i0 := 6) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

/-- The balance for the repeated prime 173 and the H2 residue of the 2-exponent
cannot hold at a 2-exponent of 22 or more. -/
theorem excludes_large_balance_z173 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 173 ∉ P)
    (E : (2 ^ m + 1) * (1 + 173 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 173 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : False := by
  classical
  have hz : Nat.Prime 173 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 173 ^ e → c ∈ ({173} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({173} : Finset ℕ) := by
    intro c hc h
    rw [Finset.mem_singleton.mp h] at hc
    exact hzP hc
  have hBd := weight_bounds hP
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({173} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight P c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * weight P p ≤ weight P c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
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
      rcases nx7 (z := 173) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · simp [weight, b7, hp]
        <;> norm_num
      · refine far_step (c := 7) (N := 181) (by decide) hfar hwp ?_
        by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
          norm_num [weight, b7, b13, b103, b823, hin, h103]
    by_cases h13 : c = 13
    · subst c
      rcases nx13 (z := 173) (by decide) hpp hd
        (F6 13 (by decide) (by decide) (hcz 13 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b13, hp]
      · refine far_step (c := 13) (N := 883) (by decide) hfar hwp ?_
        by_cases hin : 103 ∈ P <;> norm_num [weight, b13, b103, b823, hin]
    by_cases h31 : c = 31
    · subst c
      exact (hne (by norm_num [weight, hc])).elim
    by_cases h103 : c = 103
    · subst c
      rcases parent103 hpp hodd hd hl with rfl | hfar
      · norm_num [weight, b103]
      · exact far_step (c := 103) (N := 1647) (by decide) hfar hwp
          (by norm_num [weight, b103, b823])
    by_cases h127 : c = 127
    · subst c
      exact far_step (c := 127) (N := 4063) (by decide)
        (nx127 (z := 173) (by decide) hpp hd hl) hwp (by norm_num [weight, b127, hc])
    by_cases h823 : c = 823
    · subst c
      have hfar := fixed_parent_lower hpp hodd (by norm_num : Nat.Prime 823) (by decide) hd
        (F6 823 (by norm_num) (by decide) (hcz 823 hc) p hp) hl (by decide) far823
      exact far_step (c := 823) (N := 49379) (by decide) hfar hwp (by norm_num [weight, b823])
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h103, h127, h823])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight P) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 173 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight P x ∧
      weight P x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight P 3 * weight P 7 * weight P 31 * weight P 127) * (2048 / 2047)
  have h31 : 1 ≤ weight P 31 := by by_cases hin : 31 ∈ P <;> norm_num [weight, hin]
  have h127 : 1 ≤ weight P 127 := by by_cases hin : 127 ∈ P <;> norm_num [weight, b127, hin]
  have h7 : 1 ≤ weight P 7 := by
    by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
      norm_num [weight, b7, b13, b103, b823, hin, h103]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 173 ∣ x + 1), weight P x ≤ C := by
    apply mersenne_bound
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hleaf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨lt_of_lt_of_le zero_lt_one h1, h2⟩
    · exact ⟨by norm_num [weight], h7, h31, h127⟩
  have hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → (2 ^ k * 173 - 1).Prime →
      2 ^ k * 173 - 1 = 691 ∨ 2 ^ k * 173 - 1 = 2767 := by
    intro k hk1 hk7 hp
    interval_cases k <;> first | (left; decide) | (right; decide) | norm_num at hp
  have hZ : ∏ x ∈ L.filter (fun x => 173 ∣ x + 1), weight P x ≤ z173LeafBound := by
    refine (Finset.prod_le_prod
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx => (hβ x (Finset.mem_filter.mp hx).1).2)).trans ?_
    have h := zleaves_two (z := 173) (s := 5) (q0 := 691) (q1 := 2767)
      (by norm_num) (by decide) (by decide) (by decide) hsmall hL hleaf
    norm_num [z173LeafBound] at h ⊢
    exact h
  have hC0 : 0 ≤ C := by
    unfold C
    have h3zero : (0 : ℚ) ≤ weight P 3 := by norm_num [weight]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h3zero (zero_le_one.trans h7))
      (zero_le_one.trans h31)) (zero_le_one.trans h127)) (by norm_num)
  have hX : ∏ x ∈ L, weight P x ≤ C * z173LeafBound := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 173 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 173 ^ 3 : ℕ) : ℚ) / ((173 ^ 3 : ℕ) : ℚ)) *
      (C * z173LeafBound) < 2 := by
    by_cases h13 : 13 ∈ P
    · have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
      have hn31 : 31 ∉ P := fun h => kill_7_13_31 hP hz E h3P h5P h7P h13 h
      by_cases h103 : 103 ∈ P
      · have hn127 : 127 ∉ P := fun h => kill_7_13_103_127 hP hz E h3P h5P h7P h13 h103 h
        norm_num [C, weight, b7, b13, b103, b823, z173LeafBound, h13, hn31, h103, hn127]
      · by_cases hin : 127 ∈ P <;>
          norm_num [C, weight, b7, b13, b127, z173LeafBound, h13, hn31, h103, hin]
    · by_cases hin31 : 31 ∈ P <;> by_cases hin127 : 127 ∈ P <;>
        norm_num [C, weight, b7, b127, z173LeafBound, h13, hin31, hin127]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (173 : ℕ)) (le_refl 173) he)
    hC0 (by norm_num [z173LeafBound]) (le_refl z173LeafBound) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The z=173 branch of H2 is bounded by 21. -/
theorem h2_z173_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 173)
    (he : n.factorization 173 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 173 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 173 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 173 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 173).mpr rfl).2.2
  have hzP : 173 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({173} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 173)
  exact excludes_large_balance_z173 hP hzP E h4 (by omega) (by omega)

end OMA.Erdos1052Z173

namespace OMA.Erdos1052Z331

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen mersenne_bound two_pow_of_no_odd_prime one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 kill_7_13_103_127 nx7 nx13 nx103 nx127 far_step kept_parent_form
    far_of_small zleaves_two table_close kk_le)

private def b823 : ℚ := (824 / 823) * (49380 / 49378)
private def b103 : ℚ := (104 / 103) * b823
private def b127 : ℚ := (128 / 127) * (4064 / 4062)
private def z331LeafBound : ℚ :=
  (331 ^ 2 / (331 ^ 2 - 3)) * ((662 / 660) * ((2648 / 2646) * (42368 / 42366)))

private noncomputable def b13 (P : Finset ℕ) : ℚ := by
  classical
  exact if 103 ∈ P then (14 / 13) * b103 else (14 / 13) * (884 / 882)

private noncomputable def b7 (P : Finset ℕ) : ℚ := by
  classical
  exact if 13 ∈ P then (8 / 7) * b13 P else (8 / 7) * (182 / 180)

private noncomputable def weight (P : Finset ℕ) (p : ℕ) : ℚ := by
  classical
  exact if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 P else
    if p = 13 then b13 P else if p = 31 then (if 31 ∈ P then 16 / 15 else 1) else
    if p = 103 then b103 else if p = 127 then (if 127 ∈ P then b127 else 1) else
    if p = 823 then b823 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight P p ∧
      weight P p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  classical
  intro p hp
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p
    by_cases h13 : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
      norm_num [weight, b7, b13, b103, b823, h13, h103]
  by_cases h13 : p = 13
  · subst p
    by_cases h103 : 103 ∈ P <;> norm_num [weight, b13, b103, b823, h103]
  by_cases h31 : p = 31
  · subst p; norm_num [weight, hp]
  by_cases h103 : p = 103
  · subst p; norm_num [weight, b103, b823]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127, hp]
  by_cases h823 : p = 823
  · subst p; norm_num [weight, b823]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h103, if_neg h127, if_neg h823]
  exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩

private theorem parent103 {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 103 ∣ p + 1)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({331} : Finset ℕ) →
      c ∣ p + 1 → 103 ≤ c) : p = 823 ∨ 1647 ≤ p := by
  have hsmall := nx103 (z := 331) (by decide) hp hd hl
  by_contra h
  push Not at h
  obtain ⟨q, hq⟩ := hd
  have hqlo : 8 ≤ q := by omega
  have hqhi : q ≤ 15 := by omega
  have he : p = 103 * q - 1 := by omega
  rw [he] at hp hodd
  interval_cases q <;> first | omega | (norm_num at hp; done)

private theorem fixed_parent_lower {p c N : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hl : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({331} : Finset ℕ) → t ∣ p + 1 → c ≤ t)
    (hN : N + 1 ≤ 2 * c * (c + 1))
    (hfar : ∀ i j : ℕ, (c * (2 ^ i * 331 ^ j) - 1).Prime → N ≤ c * (2 ^ i * 331 ^ j) - 1) :
    N ≤ p := by
  rcases kept_parent_form (z := 331) hc hc2 hd hsq hodd hl with ⟨i, j, hij⟩ | hbig
  · have he : p = c * (2 ^ i * 331 ^ j) - 1 := by omega
    rw [he]
    exact hfar i j (he ▸ hp)
  · omega

private theorem far823 :
    ∀ i j : ℕ, (823 * (2 ^ i * 331 ^ j) - 1).Prime → 49379 ≤ 823 * (2 ^ i * 331 ^ j) - 1 := by
  apply far_of_small (i0 := 6) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

/-- The balance for the repeated prime 331 and the H2 residue of the 2-exponent
cannot hold at a 2-exponent of 22 or more. -/
theorem excludes_large_balance_z331 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 331 ∉ P)
    (E : (2 ^ m + 1) * (1 + 331 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 331 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : False := by
  classical
  have hz : Nat.Prime 331 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 331 ^ e → c ∈ ({331} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({331} : Finset ℕ) := by
    intro c hc h
    rw [Finset.mem_singleton.mp h] at hc
    exact hzP hc
  have hBd := weight_bounds hP
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({331} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight P c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * weight P p ≤ weight P c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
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
      rcases nx7 (z := 331) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · simp [weight, b7, hp]
        <;> norm_num
      · refine far_step (c := 7) (N := 181) (by decide) hfar hwp ?_
        by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
          norm_num [weight, b7, b13, b103, b823, hin, h103]
    by_cases h13 : c = 13
    · subst c
      rcases nx13 (z := 331) (by decide) hpp hd
        (F6 13 (by decide) (by decide) (hcz 13 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b13, hp]
      · refine far_step (c := 13) (N := 883) (by decide) hfar hwp ?_
        by_cases hin : 103 ∈ P <;> norm_num [weight, b13, b103, b823, hin]
    by_cases h31 : c = 31
    · subst c
      exact (hne (by norm_num [weight, hc])).elim
    by_cases h103 : c = 103
    · subst c
      rcases parent103 hpp hodd hd hl with rfl | hfar
      · norm_num [weight, b103]
      · exact far_step (c := 103) (N := 1647) (by decide) hfar hwp
          (by norm_num [weight, b103, b823])
    by_cases h127 : c = 127
    · subst c
      exact far_step (c := 127) (N := 4063) (by decide)
        (nx127 (z := 331) (by decide) hpp hd hl) hwp (by norm_num [weight, b127, hc])
    by_cases h823 : c = 823
    · subst c
      have hfar := fixed_parent_lower hpp hodd (by norm_num : Nat.Prime 823) (by decide) hd
        (F6 823 (by norm_num) (by decide) (hcz 823 hc) p hp) hl (by decide) far823
      exact far_step (c := 823) (N := 49379) (by decide) hfar hwp (by norm_num [weight, b823])
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h103, h127, h823])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight P) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 331 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight P x ∧
      weight P x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight P 3 * weight P 7 * weight P 31 * weight P 127) * (2048 / 2047)
  have h31 : 1 ≤ weight P 31 := by by_cases hin : 31 ∈ P <;> norm_num [weight, hin]
  have h127 : 1 ≤ weight P 127 := by by_cases hin : 127 ∈ P <;> norm_num [weight, b127, hin]
  have h7 : 1 ≤ weight P 7 := by
    by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
      norm_num [weight, b7, b13, b103, b823, hin, h103]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 331 ∣ x + 1), weight P x ≤ C := by
    apply mersenne_bound
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hleaf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨lt_of_lt_of_le zero_lt_one h1, h2⟩
    · exact ⟨by norm_num [weight], h7, h31, h127⟩
  have hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → (2 ^ k * 331 - 1).Prime →
      2 ^ k * 331 - 1 = 661 ∨ 2 ^ k * 331 - 1 = 2647 := by
    intro k hk1 hk7 hp
    interval_cases k <;> first | (left; decide) | (right; decide) | (norm_num at hp; done)
  have hZ : ∏ x ∈ L.filter (fun x => 331 ∣ x + 1), weight P x ≤ z331LeafBound := by
    refine (Finset.prod_le_prod
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx => (hβ x (Finset.mem_filter.mp hx).1).2)).trans ?_
    have h := zleaves_two (z := 331) (s := 7) (q0 := 661) (q1 := 2647)
      (by norm_num) (by decide) (by decide) (by decide) hsmall hL hleaf
    norm_num [z331LeafBound] at h ⊢
    exact h
  have hC0 : 0 ≤ C := by
    unfold C
    have h3zero : (0 : ℚ) ≤ weight P 3 := by norm_num [weight]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h3zero (zero_le_one.trans h7))
      (zero_le_one.trans h31)) (zero_le_one.trans h127)) (by norm_num)
  have hX : ∏ x ∈ L, weight P x ≤ C * z331LeafBound := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 331 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 331 ^ 3 : ℕ) : ℚ) / ((331 ^ 3 : ℕ) : ℚ)) *
      (C * z331LeafBound) < 2 := by
    by_cases h13 : 13 ∈ P
    · have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
      have hn31 : 31 ∉ P := fun h => kill_7_13_31 hP hz E h3P h5P h7P h13 h
      by_cases h103 : 103 ∈ P
      · have hn127 : 127 ∉ P := fun h => kill_7_13_103_127 hP hz E h3P h5P h7P h13 h103 h
        norm_num [C, weight, b7, b13, b103, b823, z331LeafBound, h13, hn31, h103, hn127]
      · by_cases hin : 127 ∈ P <;>
          norm_num [C, weight, b7, b13, b127, z331LeafBound, h13, hn31, h103, hin]
    · by_cases hin31 : 31 ∈ P <;> by_cases hin127 : 127 ∈ P <;>
        norm_num [C, weight, b7, b127, z331LeafBound, h13, hin31, hin127]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (331 : ℕ)) (le_refl 331) he)
    hC0 (by norm_num [z331LeafBound]) (le_refl z331LeafBound) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The z=331 branch of H2 is bounded by 21. -/
theorem h2_z331_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 331)
    (he : n.factorization 331 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 331 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 331 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 331 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 331).mpr rfl).2.2
  have hzP : 331 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({331} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 331)
  exact excludes_large_balance_z331 hP hzP E h4 (by omega) (by omega)

end OMA.Erdos1052Z331

namespace OMA.Erdos1052H2Bounds

def boundedPrimes : Finset ℕ := {137, 173, 229, 331}

theorem bound_for_four {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ boundedPrimes)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (he : n.factorization z % 32 = 0) (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  simp only [boundedPrimes, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact OMA.Erdos1052Z137.h2_z137_bound hn hS he h4
  · exact OMA.Erdos1052Z173.h2_z173_bound hn hS he h4
  · exact OMA.Erdos1052Z229.h2_z229_bound hn hS he h4
  · exact OMA.Erdos1052Z331.h2_z331_bound hn hS he h4

def smallerPrimes : Finset ℕ := {23, 37, 41, 53, 61, 71, 79, 83, 97}
def largerPrimes : Finset ℕ := {139, 157, 199}

def BoundedOn (candidates : Finset ℕ) : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ candidates →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

private def excludedBy33850 : Finset ℕ :=
    {67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821}

private def candidates : Finset ℕ := boundedPrimes ∪ (smallerPrimes ∪ largerPrimes)

private def smallDivisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 10000000 in
private theorem h2_range_covered :
    (List.range' 61 762).all (fun z =>
      smallDivisors.any (fun d => decide (1 < d ∧ d < z ∧ d ∣ z)) ||
        decide (z ∈ excludedBy33850 ∨ z ∈ candidates)) = true := by decide

private theorem candidates_cover_h2 {z : ℕ} (hp : z.Prime)
    (hrange : z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨
      (61 ≤ z ∧ z < 823 ∧ z ∉ excludedBy33850)) : z ∈ candidates := by
  rcases hrange with hs | ⟨hlo, hhi, hx⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> decide
  · have hz : z ∈ List.range' 61 762 := List.mem_range'_1.mpr ⟨hlo, hhi⟩
    have hh := (List.all_eq_true.mp h2_range_covered) z hz
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
    rcases hh with hd | hsettled | hc
    · obtain ⟨d, _, htest⟩ := List.any_eq_true.mp hd
      obtain ⟨hd1, hdlt, hdiv⟩ := of_decide_eq_true htest
      rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
    · exact (hx hsettled).elim
    · exact hc

theorem h2_from_remaining_cases :
    BoundedOn smallerPrimes → BoundedOn largerPrimes → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  rintro ⟨A, hsmall⟩ ⟨B, hlarge⟩
  refine ⟨max 21 (max A B), ?_⟩
  intro n hn z hz hrange hS he h20 h28 h4
  have hm := candidates_cover_h2 hz hrange
  simp only [candidates, Finset.mem_union] at hm
  rcases hm with hfour | hsm | hlg
  · exact (bound_for_four hn hfour hS he h4).trans (le_max_left _ _)
  · exact (hsmall n hn z hz hsm hS he h20 h28 h4).trans
      ((le_max_left A B).trans (le_max_right 21 (max A B)))
  · exact (hlarge n hn z hz hlg hS he h20 h28 h4).trans
      ((le_max_right A B).trans (le_max_right 21 (max A B)))

end OMA.Erdos1052H2Bounds

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)

theorem zleaves_except2 {z s s2 q0 : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 = q0)
    (hs2 : ∀ k : ℕ, 1 ≤ k → k ≤ s2 → ¬ (2 ^ k * z ^ 2 - 1).Prime) {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) :
    ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => ¬ x = q0),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) *
        ((((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2)) *
          (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2))) := by
  classical
  have hzpow : ∀ k : ℕ, ¬ z ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  have hform : ∀ x ∈ L.filter (fun x => z ∣ x + 1),
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := z) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hxz
      exact hzpow k hxz
  have hB0 : ∀ x ∈ L, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x hx).1.one_lt.le
  have hu2 : 3 ≤ 2 ^ s2 * z ^ 2 :=
    le_trans (le_trans (by omega : 3 ≤ z) (Nat.le_self_pow (by norm_num) z))
      (Nat.le_mul_of_pos_left (z ^ 2) (pow_pos (by norm_num) s2))
  have key : ∀ T : Finset ℕ,
      (∀ x ∈ T, x ∈ L ∧ ¬ x = q0 ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j) →
      ∏ x ∈ T, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) *
          ((((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2)) *
            (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2))) := by
    intro T hT
    have hA : ∏ x ∈ T.filter (fun x => z ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        (z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3) :=
      zleaf_bound (z := z) (by omega) 3 (by norm_num) _ (fun x hx => by
        obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
        obtain ⟨-, -, k, j, hk, hj, hkj⟩ := hT x hx1
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj2 : j ≤ 2 := by omega
        have h3 : z ^ 3 = z ^ j * z ^ (3 - j) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hkj, h3, mul_comm (2 ^ k)] at hzz
        have hd : z ^ (3 - j) ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_left (pow_pos hz.pos j) hzz
        exact hzpow k (dvd_trans (dvd_pow_self z (by omega)) hd))
    have hB2 : ∏ x ∈ (T.filter (fun x => ¬ z ^ 3 ∣ x + 1)).filter (fun x => z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
          ((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2) :=
      fiber_bound (u := 2 ^ s2 * z ^ 2) hu2 _ (fun x hx => by
        obtain ⟨hx1, hz2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx2, hz3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨hxL, -, k, j, hk, hj, hkj⟩ := hT x hx2
        have h1 : 2 ≤ j := by
          by_contra hlt
          have hj1 : j = 1 := by omega
          subst hj1
          rw [hkj, pow_one, pow_two] at hz2
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right hz.pos hz2)
        have h2 : j ≤ 2 := by
          by_contra hgt
          apply hz3
          rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
        have hj2 : j = 2 := by omega
        rw [hj2] at hkj
        have hks : s2 < k := by
          by_contra hle
          have hx' : x = 2 ^ k * z ^ 2 - 1 := by omega
          exact hs2 k hk (by omega) (hx' ▸ (hLp x hxL).1)
        refine ⟨k - s2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]
        congr 2
        omega)
    have hB1 : ∏ x ∈ (T.filter (fun x => ¬ z ^ 3 ∣ x + 1)).filter (fun x => ¬ z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
          ((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2) :=
      fiber_bound (u := 2 ^ s * z)
        (le_trans (by omega : 3 ≤ z) (Nat.le_mul_of_pos_left z (pow_pos (by norm_num) s))) _
        (fun x hx => by
          obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx2, -⟩ := Finset.mem_filter.mp hx1
          obtain ⟨hxL, hxq, k, j, hk, hj, hkj⟩ := hT x hx2
          have hj1 : j = 1 := by
            by_contra hne
            apply hzz
            rw [hkj]
            exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
          rw [hj1, pow_one] at hkj
          have hks : s < k := by
            by_contra hle
            have hx' : x = 2 ^ k * z - 1 := by omega
            apply hxq
            rw [hx']
            exact hs k hk (by omega) (hx' ▸ (hLp x hxL).1)
          refine ⟨k - s, by omega, ?_⟩
          rw [hkj, ← mul_assoc, ← pow_add]
          congr 2
          omega)
    have hn : ∀ S : Finset ℕ, S ⊆ T → (0 : ℚ) ≤ ∏ x ∈ S, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      fun S hS => Finset.prod_nonneg fun x hx => hB0 x (hT x (hS hx)).1
    have h125 : (125 : ℚ) ≤ (z : ℚ) ^ 3 := by
      have h' : 125 ≤ z ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hz5 3)
      exact_mod_cast h'
    have hu2q : (3 : ℚ) ≤ ((2 ^ s2 * z ^ 2 : ℕ) : ℚ) := by exact_mod_cast hu2
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun x => z ^ 3 ∣ x + 1),
      ← Finset.prod_filter_mul_prod_filter_not (T.filter (fun x => ¬ z ^ 3 ∣ x + 1))
        (fun x => z ^ 2 ∣ x + 1)]
    refine mul_le_mul hA (mul_le_mul hB2 hB1 ?_ ?_) ?_ ?_
    · exact hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    · exact div_nonneg (by positivity) (by linarith)
    · exact mul_nonneg
        (hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1))
        (hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1))
    · exact div_nonneg (by positivity) (by linarith)
  exact key _ (fun x hx =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2,
      hform x (Finset.mem_filter.mp hx).1⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

namespace OMA.Erdos1052Z61

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen mersenne_bound two_pow_of_no_odd_prime one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 kill_7_13_103_127 nx7 nx13 nx103 nx127 far_step kept_parent_form
    far_of_small zleaves_two table_close kk_le)

private def b487 : ℚ := (488 / 487) * (15584 / 15582)
private def b1951 : ℚ := (1952 / 1951) * (15608 / 15606)
private def b823 : ℚ := (824 / 823) * (52672 / 52670)
private def b103 : ℚ := (104 / 103) * b823
private def b127 : ℚ := (128 / 127) * (4064 / 4062)
private def z61LeafBound : ℚ :=
  b487 * (b1951 * ((61 ^ 2 / (61 ^ 2 - 3)) * (7808 / 7806)))

private noncomputable def b13 (P : Finset ℕ) : ℚ := by
  classical
  exact if 103 ∈ P then (14 / 13) * b103 else (14 / 13) * (884 / 882)

private noncomputable def b7 (P : Finset ℕ) : ℚ := by
  classical
  exact if 13 ∈ P then (8 / 7) * b13 P else (8 / 7) * (182 / 180)

private noncomputable def weight (P : Finset ℕ) (p : ℕ) : ℚ := by
  classical
  exact if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 P else
    if p = 13 then b13 P else if p = 31 then (if 31 ∈ P then 16 / 15 else 1) else
    if p = 103 then b103 else if p = 127 then (if 127 ∈ P then b127 else 1) else
    if p = 487 then b487 else if p = 1951 then b1951 else
    if p = 823 then b823 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight P p ∧
      weight P p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  classical
  intro p hp
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p
    by_cases h13 : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
      norm_num [weight, b7, b13, b103, b823, h13, h103]
  by_cases h13 : p = 13
  · subst p
    by_cases h103 : 103 ∈ P <;> norm_num [weight, b13, b103, b823, h103]
  by_cases h31 : p = 31
  · subst p; norm_num [weight, hp]
  by_cases h103 : p = 103
  · subst p; norm_num [weight, b103, b823]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127, hp]
  by_cases h487 : p = 487
  · subst p; norm_num [weight, b487]
  by_cases h1951 : p = 1951
  · subst p; norm_num [weight, b1951]
  by_cases h823 : p = 823
  · subst p; norm_num [weight, b823]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h103, if_neg h127, if_neg h487, if_neg h1951, if_neg h823]
  exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩

private theorem parent103 {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 103 ∣ p + 1)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({61} : Finset ℕ) →
      c ∣ p + 1 → 103 ≤ c) : p = 823 ∨ 1647 ≤ p := by
  have hsmall := nx103 (z := 61) (by decide) hp hd hl
  by_contra h
  push Not at h
  obtain ⟨q, hq⟩ := hd
  have hqlo : 8 ≤ q := by omega
  have hqhi : q ≤ 15 := by omega
  have he : p = 103 * q - 1 := by omega
  rw [he] at hp hodd
  interval_cases q <;> first | omega | (norm_num at hp)

private theorem fixed_parent_lower {p c N : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hl : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({61} : Finset ℕ) → t ∣ p + 1 → c ≤ t)
    (hN : N + 1 ≤ 2 * c * (c + 1))
    (hfar : ∀ i j : ℕ, (c * (2 ^ i * 61 ^ j) - 1).Prime → N ≤ c * (2 ^ i * 61 ^ j) - 1) :
    N ≤ p := by
  rcases kept_parent_form (z := 61) hc hc2 hd hsq hodd hl with ⟨i, j, hij⟩ | hbig
  · have he : p = c * (2 ^ i * 61 ^ j) - 1 := by omega
    rw [he]
    exact hfar i j (he ▸ hp)
  · omega

private theorem far487 :
    ∀ i j : ℕ, (487 * (2 ^ i * 61 ^ j) - 1).Prime → 15583 ≤ 487 * (2 ^ i * 61 ^ j) - 1 := by
  apply far_of_small (i0 := 5) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem far1951 :
    ∀ i j : ℕ, (1951 * (2 ^ i * 61 ^ j) - 1).Prime → 15607 ≤ 1951 * (2 ^ i * 61 ^ j) - 1 := by
  apply far_of_small (i0 := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem far823 :
    ∀ i j : ℕ, (823 * (2 ^ i * 61 ^ j) - 1).Prime → 52671 ≤ 823 * (2 ^ i * 61 ^ j) - 1 := by
  apply far_of_small (i0 := 6) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem divides_2pow61 {c k : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ 2 ^ k * 61) : c = 61 := by
  rcases hc.dvd_mul.mp hd with htwo | hz
  · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow htwo))).elim
  · exact (Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 61)).mp hz

private theorem leaves61 {L : Finset ℕ} {β : ℕ → ℚ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 61)
    (hβ : ∀ x ∈ L, 1 ≤ β x ∧ β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1))
    (hb487 : β 487 = b487) (hb1951 : β 1951 = b1951) :
    ∏ x ∈ L.filter (fun x => 61 ∣ x + 1), β x ≤ z61LeafBound := by
  classical
  let Q := L.filter (fun x => 61 ∣ x + 1)
  let R := (Q.erase 487).erase 1951
  let L' := insert 487 (insert 1951 L)
  have hLp' : ∀ x ∈ L', x.Prime ∧ x ≠ 2 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    · exact hLp x hx
  have hleaf' : ∀ x ∈ L', ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 61 := by
    intro x hx c hc hc2 hd
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact divides_2pow61 (k := 3) hc hc2 hd
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact divides_2pow61 (k := 5) hc hc2 hd
    · exact hleaf x hx c hc hc2 hd
  have hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → (2 ^ k * 61 - 1).Prime →
      2 ^ k * 61 - 1 = 487 ∨ 2 ^ k * 61 - 1 = 1951 := by
    intro k hk1 hk7 hp
    interval_cases k <;> first | (left; decide) | (right; decide) | (norm_num at hp)
  have hfilter : L'.filter (fun x => 61 ∣ x + 1) = insert 487 (insert 1951 R) := by
    ext x
    by_cases hx : x = 487
    · subst x
      simp [L', show 61 ∣ (487 + 1 : ℕ) by decide]
    by_cases hy : x = 1951
    · subst x
      simp [L', show 61 ∣ (1951 + 1 : ℕ) by decide]
    · simp [L', Q, R, hx, hy]
  have hnot487 : 487 ∉ insert 1951 R := by simp [R]
  have hnot1951 : 1951 ∉ R := Finset.notMem_erase 1951 _
  have he : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (61 ^ 2 / (61 ^ 2 - 3)) * (7808 / 7806) := by
    have h := zleaves_two (z := 61) (s := 7) (q0 := 487) (q1 := 1951)
      (by norm_num) (by decide) (by decide) (by decide) hsmall hLp' hleaf'
    rw [hfilter, Finset.prod_insert hnot487, Finset.prod_insert hnot1951] at h
    norm_num at h ⊢
    linarith
  have hsub : Q ⊆ insert 487 (insert 1951 R) := by
    intro x hx
    by_cases h : x = 487
    · subst x; simp
    by_cases h' : x = 1951
    · subst x; simp
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨h', Finset.mem_erase.mpr ⟨h, hx⟩⟩))
  have hRsub : R ⊆ L := fun x hx =>
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))).1
  have hleft : ∏ x ∈ Q, β x ≤ β 487 * (β 1951 * ∏ x ∈ R, β x) := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [hb487]; norm_num [b487]
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [hb1951]; norm_num [b1951]
        · exact (hβ x (hRsub hx)).1)
    rwa [Finset.prod_insert hnot487, Finset.prod_insert hnot1951] at h
  have hright : ∏ x ∈ R, β x ≤ ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hRsub hx)).1)
      (fun x hx => (hβ x (hRsub hx)).2)
  rw [hb487, hb1951] at hleft
  exact hleft.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hright.trans he)
    (by norm_num [b1951])) (by norm_num [b487]))

/-- The balance for the repeated prime 61 and the H2 residue of the 2-exponent
cannot hold at a 2-exponent of 22 or more. -/
theorem excludes_large_balance_z61 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 61 ∉ P)
    (E : (2 ^ m + 1) * (1 + 61 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 61 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : False := by
  classical
  have hz : Nat.Prime 61 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 61 ^ e → c ∈ ({61} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({61} : Finset ℕ) := by
    intro c hc h
    rw [Finset.mem_singleton.mp h] at hc
    exact hzP hc
  have hBd := weight_bounds hP
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({61} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight P c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * weight P p ≤ weight P c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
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
      rcases nx7 (z := 61) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7, hp]
      · refine far_step (c := 7) (N := 181) (by decide) hfar hwp ?_
        by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
          norm_num [weight, b7, b13, b103, b823, hin, h103]
    by_cases h13 : c = 13
    · subst c
      rcases nx13 (z := 61) (by decide) hpp hd
        (F6 13 (by decide) (by decide) (hcz 13 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b13, hp]
      · refine far_step (c := 13) (N := 883) (by decide) hfar hwp ?_
        by_cases hin : 103 ∈ P <;> norm_num [weight, b13, b103, b823, hin]
    by_cases h31 : c = 31
    · subst c
      exact (hne (by norm_num [weight, hc])).elim
    by_cases h103 : c = 103
    · subst c
      rcases parent103 hpp hodd hd hl with rfl | hfar
      · norm_num [weight, b103]
      · exact far_step (c := 103) (N := 1647) (by decide) hfar hwp
          (by norm_num [weight, b103, b823])
    by_cases h127 : c = 127
    · subst c
      exact far_step (c := 127) (N := 4063) (by decide)
        (nx127 (z := 61) (by decide) hpp hd hl) hwp (by norm_num [weight, b127, hc])
    by_cases h487 : c = 487
    · subst c
      have hfar := fixed_parent_lower hpp hodd (by norm_num : Nat.Prime 487) (by decide) hd
        (F6 487 (by norm_num) (by decide) (hcz 487 hc) p hp) hl (by decide) far487
      exact far_step (c := 487) (N := 15583) (by decide) hfar hwp (by norm_num [weight, b487])
    by_cases h1951 : c = 1951
    · subst c
      have hfar := fixed_parent_lower hpp hodd (by norm_num : Nat.Prime 1951) (by decide) hd
        (F6 1951 (by norm_num) (by decide) (hcz 1951 hc) p hp) hl (by decide) far1951
      exact far_step (c := 1951) (N := 15607) (by decide) hfar hwp (by norm_num [weight, b1951])
    by_cases h823 : c = 823
    · subst c
      have hfar := fixed_parent_lower hpp hodd (by norm_num : Nat.Prime 823) (by decide) hd
        (F6 823 (by norm_num) (by decide) (hcz 823 hc) p hp) hl (by decide) far823
      exact far_step (c := 823) (N := 52671) (by decide) hfar hwp (by norm_num [weight, b823])
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h103, h127, h487, h1951, h823])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight P) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 61 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight P x ∧
      weight P x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight P 3 * weight P 7 * weight P 31 * weight P 127) * (2048 / 2047)
  have h31 : 1 ≤ weight P 31 := by by_cases hin : 31 ∈ P <;> norm_num [weight, hin]
  have h127 : 1 ≤ weight P 127 := by by_cases hin : 127 ∈ P <;> norm_num [weight, b127, hin]
  have h7 : 1 ≤ weight P 7 := by
    by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
      norm_num [weight, b7, b13, b103, b823, hin, h103]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 61 ∣ x + 1), weight P x ≤ C := by
    apply mersenne_bound
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hleaf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨lt_of_lt_of_le zero_lt_one h1, h2⟩
    · exact ⟨by norm_num [weight], h7, h31, h127⟩
  have hZ := leaves61 hL hleaf hβ (by norm_num [weight]) (by norm_num [weight])
  have hC0 : 0 ≤ C := by
    unfold C
    have h3zero : (0 : ℚ) ≤ weight P 3 := by norm_num [weight]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h3zero (zero_le_one.trans h7))
      (zero_le_one.trans h31)) (zero_le_one.trans h127)) (by norm_num)
  have hX : ∏ x ∈ L, weight P x ≤ C * z61LeafBound := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 61 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 61 ^ 3 : ℕ) : ℚ) / ((61 ^ 3 : ℕ) : ℚ)) *
      (C * z61LeafBound) < 2 := by
    by_cases h13 : 13 ∈ P
    · have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
      have hn31 : 31 ∉ P := fun h => kill_7_13_31 hP hz E h3P h5P h7P h13 h
      by_cases h103 : 103 ∈ P
      · have hn127 : 127 ∉ P := fun h => kill_7_13_103_127 hP hz E h3P h5P h7P h13 h103 h
        norm_num [C, weight, b7, b13, b103, b823, b487, b1951, z61LeafBound, h13, hn31, h103, hn127]
      · by_cases hin : 127 ∈ P <;>
          norm_num [C, weight, b7, b13, b487, b1951, b127, z61LeafBound, h13, hn31, h103, hin]
    · by_cases hin31 : 31 ∈ P <;> by_cases hin127 : 127 ∈ P <;>
        norm_num [C, weight, b7, b487, b1951, b127, z61LeafBound, h13, hin31, hin127]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (61 : ℕ)) (le_refl 61) he)
    hC0 (by norm_num [z61LeafBound, b487, b1951]) (le_refl z61LeafBound) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The z=61 branch of H2 is bounded by 21. -/
theorem h2_z61_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 61)
    (he : n.factorization 61 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 61 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 61 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 61 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 61).mpr rfl).2.2
  have hzP : 61 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({61} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 61)
  exact excludes_large_balance_z61 hP hzP E h4 (by omega) (by omega)

end OMA.Erdos1052Z61

namespace OMA.Erdos1052Z71

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen mersenne_bound two_pow_of_no_odd_prime one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 kill_7_13_103_127 nx7 nx13 nx103 nx127 far_step kept_parent_form
    zleaves_except2 table_close kk_le)

private def b283 : ℚ := (284 / 283) * (40186 / 40184)
private def b823 : ℚ := (824 / 823) * (116866 / 116864)
private def b103 : ℚ := (104 / 103) * b823
private def b127 : ℚ := (128 / 127) * (4064 / 4062)
private def z71LeafBound : ℚ :=
  b283 * ((71 ^ 3 / (71 ^ 3 - 3)) * ((645248 / 645246) * (72704 / 72702)))

private noncomputable def b13 (P : Finset ℕ) : ℚ := by
  classical
  exact if 103 ∈ P then (14 / 13) * b103 else (14 / 13) * (884 / 882)

private noncomputable def b7 (P : Finset ℕ) : ℚ := by
  classical
  exact if 13 ∈ P then (8 / 7) * b13 P else (8 / 7) * (182 / 180)

private noncomputable def weight (P : Finset ℕ) (p : ℕ) : ℚ := by
  classical
  exact if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 P else
    if p = 13 then b13 P else if p = 31 then (if 31 ∈ P then 16 / 15 else 1) else
    if p = 103 then b103 else if p = 127 then (if 127 ∈ P then b127 else 1) else
    if p = 283 then b283 else if p = 823 then b823 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight P p ∧
      weight P p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  classical
  intro p hp
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p
    by_cases h13 : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
      norm_num [weight, b7, b13, b103, b823, h13, h103]
  by_cases h13 : p = 13
  · subst p
    by_cases h103 : 103 ∈ P <;> norm_num [weight, b13, b103, b823, h103]
  by_cases h31 : p = 31
  · subst p; norm_num [weight, hp]
  by_cases h103 : p = 103
  · subst p; norm_num [weight, b103, b823]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127, hp]
  by_cases h283 : p = 283
  · subst p; norm_num [weight, b283]
  by_cases h823 : p = 823
  · subst p; norm_num [weight, b823]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h103, if_neg h127, if_neg h283, if_neg h823]
  exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩

private theorem parent103 {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 103 ∣ p + 1)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({71} : Finset ℕ) →
      c ∣ p + 1 → 103 ≤ c) : p = 823 ∨ 1647 ≤ p := by
  have hsmall := nx103 (z := 71) (by decide) hp hd hl
  by_contra h
  push Not at h
  obtain ⟨q, hq⟩ := hd
  have hqlo : 8 ≤ q := by omega
  have hqhi : q ≤ 15 := by omega
  have he : p = 103 * q - 1 := by omega
  rw [he] at hp hodd
  interval_cases q <;> first | omega | (norm_num at hp; done)

private theorem fixed_parent_lower {p c N : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hl : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({71} : Finset ℕ) → t ∣ p + 1 → c ≤ t)
    (hN : N + 1 ≤ 2 * c * (c + 1))
    (hfar : ∀ i j : ℕ, (c * (2 ^ i * 71 ^ j) - 1).Prime → N ≤ c * (2 ^ i * 71 ^ j) - 1) :
    N ≤ p := by
  rcases kept_parent_form (z := 71) hc hc2 hd hsq hodd hl with ⟨i, j, hij⟩ | hbig
  · have he : p = c * (2 ^ i * 71 ^ j) - 1 := by omega
    rw [he]
    exact hfar i j (he ▸ hp)
  · omega

private theorem far_parent71 {q : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1)
    (hsmall : ∀ i : ℕ, i < 8 → ¬ (q * 2 ^ i - 1).Prime) :
    ∀ i j : ℕ, (q * (2 ^ i * 71 ^ j) - 1).Prime → 142 * q - 1 ≤ q * (2 ^ i * 71 ^ j) - 1 := by
  intro i j hp
  have key : ∀ w : ℕ, 142 ≤ w → 142 * q - 1 ≤ q * w - 1 := by
    intro w hw
    rw [Nat.mul_comm 142 q]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_left q hw) 1
  by_cases hj : j = 0
  · subst j
    rw [pow_zero, mul_one] at hp ⊢
    by_cases hi : i < 8
    · exact (hsmall i hi hp).elim
    · exact key _ ((by decide : 142 ≤ 2 ^ 8).trans
        (Nat.pow_le_pow_right (by decide) (show 8 ≤ i by omega)))
  · have hzj : 71 ≤ (71 : ℕ) ^ j := Nat.le_self_pow hj 71
    by_cases hi : i = 0
    · subst i
      rw [pow_zero, one_mul] at hp ⊢
      exfalso
      have hodd : (q * 71 ^ j) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod, hqodd]
        norm_num
      have hbig : 3 * 3 ≤ q * 71 ^ j := Nat.mul_le_mul hq (le_trans (by decide) hzj)
      rcases hp.eq_two_or_odd with h2 | h2 <;> omega
    · apply key
      have h2i : 2 ≤ (2 : ℕ) ^ i :=
        le_trans (by decide) (Nat.pow_le_pow_right (by decide) (show 1 ≤ i by omega))
      exact Nat.mul_le_mul h2i hzj

private theorem far283 :
    ∀ i j : ℕ, (283 * (2 ^ i * 71 ^ j) - 1).Prime → 40185 ≤ 283 * (2 ^ i * 71 ^ j) - 1 := by
  apply far_parent71 (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem far823 :
    ∀ i j : ℕ, (823 * (2 ^ i * 71 ^ j) - 1).Prime → 116865 ≤ 823 * (2 ^ i * 71 ^ j) - 1 := by
  apply far_parent71 (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem leaves71 {L : Finset ℕ} {β : ℕ → ℚ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 71)
    (hβ : ∀ x ∈ L, 1 ≤ β x ∧ β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1))
    (hb : β 283 = b283) :
    ∏ x ∈ L.filter (fun x => 71 ∣ x + 1), β x ≤ z71LeafBound := by
  classical
  let Q := L.filter (fun x => 71 ∣ x + 1)
  let R := Q.erase 283
  have hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → (2 ^ k * 71 - 1).Prime →
      2 ^ k * 71 - 1 = 283 := by
    intro k hk1 hk10 hp
    interval_cases k <;> first | decide | (norm_num at hp; done)
  have hsmall2 : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → ¬ (2 ^ k * 71 ^ 2 - 1).Prime := by
    intro k hk1 hk7
    interval_cases k <;> norm_num
  have hfilter : (L.filter (fun x => 71 ∣ x + 1)).filter (fun x => ¬ x = 283) = R := by
    ext x
    simp [Q, R, and_comm]
  have he : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (71 ^ 3 / (71 ^ 3 - 3)) * ((645248 / 645246) * (72704 / 72702)) := by
    have h := zleaves_except2 (z := 71) (s := 10) (s2 := 7) (q0 := 283)
      (by norm_num) (by decide) hsmall hsmall2 hLp hleaf
    rw [hfilter] at h
    norm_num at h ⊢
    exact h
  have hsub : Q ⊆ insert 283 R := by
    intro x hx
    by_cases heq : x = 283
    · subst x; simp
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hx⟩)
  have hRsub : R ⊆ L := fun x hx => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
  have hleft : ∏ x ∈ Q, β x ≤ β 283 * ∏ x ∈ R, β x := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [hb]; norm_num [b283]
        · exact (hβ x (hRsub hx)).1)
    rwa [Finset.prod_insert (Finset.notMem_erase 283 Q)] at h
  have hright : ∏ x ∈ R, β x ≤ ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hRsub hx)).1)
      (fun x hx => (hβ x (hRsub hx)).2)
  rw [hb] at hleft
  exact hleft.trans (mul_le_mul_of_nonneg_left (hright.trans he) (by norm_num [b283]))

/-- The balance for the repeated prime 71 and the H2 residue of the 2-exponent
cannot hold at a 2-exponent of 22 or more. -/
theorem excludes_large_balance_z71 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 71 ∉ P)
    (E : (2 ^ m + 1) * (1 + 71 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 71 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : False := by
  classical
  have hz : Nat.Prime 71 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 71 ^ e → c ∈ ({71} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({71} : Finset ℕ) := by
    intro c hc h
    rw [Finset.mem_singleton.mp h] at hc
    exact hzP hc
  have hBd := weight_bounds hP
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({71} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight P c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * weight P p ≤ weight P c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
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
      rcases nx7 (z := 71) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · simp [weight, b7, hp]
        <;> norm_num
      · refine far_step (c := 7) (N := 181) (by decide) hfar hwp ?_
        by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
          norm_num [weight, b7, b13, b103, b823, hin, h103]
    by_cases h13 : c = 13
    · subst c
      rcases nx13 (z := 71) (by decide) hpp hd
        (F6 13 (by decide) (by decide) (hcz 13 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b13, hp]
      · refine far_step (c := 13) (N := 883) (by decide) hfar hwp ?_
        by_cases hin : 103 ∈ P <;> norm_num [weight, b13, b103, b823, hin]
    by_cases h31 : c = 31
    · subst c
      exact (hne (by norm_num [weight, hc])).elim
    by_cases h103 : c = 103
    · subst c
      rcases parent103 hpp hodd hd hl with rfl | hfar
      · norm_num [weight, b103]
      · exact far_step (c := 103) (N := 1647) (by decide) hfar hwp
          (by norm_num [weight, b103, b823])
    by_cases h127 : c = 127
    · subst c
      exact far_step (c := 127) (N := 4063) (by decide)
        (nx127 (z := 71) (by decide) hpp hd hl) hwp (by norm_num [weight, b127, hc])
    by_cases h283 : c = 283
    · subst c
      have hfar := fixed_parent_lower hpp hodd (by norm_num : Nat.Prime 283) (by decide) hd
        (F6 283 (by norm_num) (by decide) (hcz 283 hc) p hp) hl (by decide) far283
      exact far_step (c := 283) (N := 40185) (by decide) hfar hwp (by norm_num [weight, b283])
    by_cases h823 : c = 823
    · subst c
      have hfar := fixed_parent_lower hpp hodd (by norm_num : Nat.Prime 823) (by decide) hd
        (F6 823 (by norm_num) (by decide) (hcz 823 hc) p hp) hl (by decide) far823
      exact far_step (c := 823) (N := 116865) (by decide) hfar hwp (by norm_num [weight, b823])
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h103, h127, h283, h823])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight P) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 71 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight P x ∧
      weight P x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight P 3 * weight P 7 * weight P 31 * weight P 127) * (2048 / 2047)
  have h31 : 1 ≤ weight P 31 := by by_cases hin : 31 ∈ P <;> norm_num [weight, hin]
  have h127 : 1 ≤ weight P 127 := by by_cases hin : 127 ∈ P <;> norm_num [weight, b127, hin]
  have h7 : 1 ≤ weight P 7 := by
    by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
      norm_num [weight, b7, b13, b103, b823, hin, h103]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 71 ∣ x + 1), weight P x ≤ C := by
    apply mersenne_bound
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hleaf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨lt_of_lt_of_le zero_lt_one h1, h2⟩
    · exact ⟨by norm_num [weight], h7, h31, h127⟩
  have hZ := leaves71 hL hleaf hβ (by norm_num [weight])
  have hC0 : 0 ≤ C := by
    unfold C
    have h3zero : (0 : ℚ) ≤ weight P 3 := by norm_num [weight]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h3zero (zero_le_one.trans h7))
      (zero_le_one.trans h31)) (zero_le_one.trans h127)) (by norm_num)
  have hX : ∏ x ∈ L, weight P x ≤ C * z71LeafBound := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 71 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 71 ^ 3 : ℕ) : ℚ) / ((71 ^ 3 : ℕ) : ℚ)) *
      (C * z71LeafBound) < 2 := by
    by_cases h13 : 13 ∈ P
    · have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
      have hn31 : 31 ∉ P := fun h => kill_7_13_31 hP hz E h3P h5P h7P h13 h
      by_cases h103 : 103 ∈ P
      · have hn127 : 127 ∉ P := fun h => kill_7_13_103_127 hP hz E h3P h5P h7P h13 h103 h
        norm_num [C, weight, b7, b13, b103, b823, b283, z71LeafBound, h13, hn31, h103, hn127]
      · by_cases hin : 127 ∈ P <;>
          norm_num [C, weight, b7, b13, b283, b127, z71LeafBound, h13, hn31, h103, hin]
    · by_cases hin31 : 31 ∈ P <;> by_cases hin127 : 127 ∈ P <;>
        norm_num [C, weight, b7, b283, b127, z71LeafBound, h13, hin31, hin127]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (71 : ℕ)) (le_refl 71) he)
    hC0 (by norm_num [z71LeafBound, b283]) (le_refl z71LeafBound) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The z=71 branch of H2 is bounded by 21. -/
theorem h2_z71_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 71)
    (he : n.factorization 71 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 71 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 71 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 71 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 71).mpr rfl).2.2
  have hzP : 71 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({71} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 71)
  exact excludes_large_balance_z71 hP hzP E h4 (by omega) (by omega)

end OMA.Erdos1052Z71

namespace OMA.Erdos1052Z157

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen mersenne_bound two_pow_of_no_odd_prime one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 kill_7_13_103_127 nx7 nx13 nx103 nx127 far_step kept_parent_form
    far_of_small zleaves_two table_close kk_le)

private def b2503 : ℚ := (2504 / 2503) * (20024 / 20022)
private def b313 : ℚ := (314 / 313) * b2503
private def b5023 : ℚ := (5024 / 5023) * (1285888 / 1285886)
private def b823 : ℚ := (824 / 823) * (258422 / 258420)
private def b103 : ℚ := (104 / 103) * b823
private def b127 : ℚ := (128 / 127) * (4064 / 4062)
private def z157LeafBound : ℚ :=
  (b313 * b5023) * ((157 ^ 2 / (157 ^ 2 - 3)) * (20096 / 20094))

private noncomputable def b13 (P : Finset ℕ) : ℚ := by
  classical
  exact if 103 ∈ P then (14 / 13) * b103 else (14 / 13) * (884 / 882)

private noncomputable def b7 (P : Finset ℕ) : ℚ := by
  classical
  exact if 13 ∈ P then (8 / 7) * b13 P else (8 / 7) * (182 / 180)

private noncomputable def weight (P : Finset ℕ) (p : ℕ) : ℚ := by
  classical
  exact if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 P else
    if p = 13 then b13 P else if p = 31 then (if 31 ∈ P then 16 / 15 else 1) else
    if p = 103 then b103 else if p = 127 then (if 127 ∈ P then b127 else 1) else
    if p = 823 then b823 else if p = 313 then b313 else
    if p = 2503 then b2503 else if p = 5023 then b5023 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight P p ∧
      weight P p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  classical
  intro p hp
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p
    by_cases h13 : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
      norm_num [weight, b7, b13, b103, b823, h13, h103]
  by_cases h13 : p = 13
  · subst p
    by_cases h103 : 103 ∈ P <;> norm_num [weight, b13, b103, b823, h103]
  by_cases h31 : p = 31
  · subst p; norm_num [weight, hp]
  by_cases h103 : p = 103
  · subst p; norm_num [weight, b103, b823]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127, hp]
  by_cases h823 : p = 823
  · subst p; norm_num [weight, b823]
  by_cases h313 : p = 313
  · subst p; norm_num [weight, b313, b2503]
  by_cases h2503 : p = 2503
  · subst p; norm_num [weight, b2503]
  by_cases h5023 : p = 5023
  · subst p; norm_num [weight, b5023]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h103, if_neg h127, if_neg h823, if_neg h313, if_neg h2503, if_neg h5023]
  exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩

private theorem parent103 {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 103 ∣ p + 1)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({157} : Finset ℕ) →
      c ∣ p + 1 → 103 ≤ c) : p = 823 ∨ 1647 ≤ p := by
  have hsmall := nx103 (z := 157) (by decide) hp hd hl
  by_contra h
  push Not at h
  obtain ⟨q, hq⟩ := hd
  have hqlo : 8 ≤ q := by omega
  have hqhi : q ≤ 15 := by omega
  have he : p = 103 * q - 1 := by omega
  rw [he] at hp hodd
  interval_cases q <;> first | omega | (norm_num at hp; done)

private theorem fixed_parent_lower {p c N : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hl : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({157} : Finset ℕ) → t ∣ p + 1 → c ≤ t)
    (hN : N + 1 ≤ 2 * c * (c + 1))
    (hfar : ∀ i j : ℕ, (c * (2 ^ i * 157 ^ j) - 1).Prime → N ≤ c * (2 ^ i * 157 ^ j) - 1) :
    N ≤ p := by
  rcases kept_parent_form (z := 157) hc hc2 hd hsq hodd hl with ⟨i, j, hij⟩ | hbig
  · have he : p = c * (2 ^ i * 157 ^ j) - 1 := by omega
    rw [he]
    exact hfar i j (he ▸ hp)
  · omega

private theorem far823 :
    ∀ i j : ℕ, (823 * (2 ^ i * 157 ^ j) - 1).Prime → 258421 ≤ 823 * (2 ^ i * 157 ^ j) - 1 := by
  have h := far_of_small (z := 157) (q0 := 823) (Nq := 210687) (i0 := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i hi; interval_cases i <;> norm_num)
  intro i j hp
  by_cases hj : j = 0
  · subst j
    have hlo := h i 0 hp
    rw [pow_zero, mul_one] at hp hlo ⊢
    have hi : 8 ≤ i := by
      by_contra hn
      have hi' : i < 8 := by omega
      interval_cases i <;> norm_num at hlo
    by_cases h8 : i = 8
    · subst i; norm_num at hp
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ i by omega)
      have hmul := Nat.mul_le_mul_left 823 hpow
      omega
  · have hzj : 157 ≤ 157 ^ j := Nat.le_self_pow hj _
    by_cases hi : i = 0
    · subst i
      rw [pow_zero, one_mul] at hp
      have hodd : (823 * 157 ^ j) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod]
        simp
      have hbig := Nat.mul_le_mul_left 823 hzj
      rcases hp.eq_two_or_odd with h2 | h2 <;> omega
    · have h2i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ i by omega)
      have hmul := Nat.mul_le_mul_left 823 (Nat.mul_le_mul h2i hzj)
      omega

private theorem far2503 :
    ∀ i j : ℕ, (2503 * (2 ^ i * 157 ^ j) - 1).Prime → 20023 ≤ 2503 * (2 ^ i * 157 ^ j) - 1 := by
  apply far_of_small (i0 := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem far5023 :
    ∀ i j : ℕ, (5023 * (2 ^ i * 157 ^ j) - 1).Prime → 1285887 ≤ 5023 * (2 ^ i * 157 ^ j) - 1 := by
  apply far_of_small (i0 := 8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem parent313 {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 313 ∣ p + 1) (hsq : ¬ 313 * 313 ∣ p + 1)
    (hl : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({157} : Finset ℕ) → t ∣ p + 1 → 313 ≤ t) :
    p = 2503 ∨ 40063 ≤ p := by
  rcases kept_parent_form (z := 157) (by norm_num : Nat.Prime 313) (by decide) hd hsq hodd hl
    with ⟨i, j, hform⟩ | hbig
  · have hpp : p = 313 * (2 ^ i * 157 ^ j) - 1 := by omega
    by_cases hj : j = 0
    · subst j
      rw [pow_zero, mul_one] at hpp
      by_cases hi : i < 7
      · rw [hpp] at hp
        interval_cases i <;> first | (left; omega) | (norm_num at hp; done)
      · right
        have hlo := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ i by omega)
        have hmul := Nat.mul_le_mul_left 313 hlo
        omega
    · have hi : i ≠ 0 := by
        intro hi
        subst i
        simp only [pow_zero, one_mul] at hform
        have hodd' : (313 * 157 ^ j) % 2 = 1 := by
          rw [Nat.mul_mod, Nat.pow_mod]
          simp
        omega
      have h2i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ i by omega)
      have hzj : 157 ≤ 157 ^ j := Nat.le_self_pow hj _
      have hmul := Nat.mul_le_mul_left 313 (Nat.mul_le_mul h2i hzj)
      right
      omega
  · right
    omega

private theorem leaves157 {L : Finset ℕ} {β : ℕ → ℚ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 157)
    (hβ : ∀ x ∈ L, 1 ≤ β x ∧ β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1))
    (hb313 : β 313 = b313) (hb5023 : β 5023 = b5023) :
    ∏ x ∈ L.filter (fun x => 157 ∣ x + 1), β x ≤ z157LeafBound := by
  classical
  let Q := L.filter (fun x => 157 ∣ x + 1)
  let R := (Q.erase 313).erase 5023
  let L' := insert 313 (insert 5023 L)
  have hLp' : ∀ x ∈ L', x.Prime ∧ x ≠ 2 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · norm_num
      · exact hLp x hx
  have extra_leaf (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (i : ℕ)
      (hd : r ∣ 2 ^ i * 157) : r = 157 := by
    rcases hr.dvd_mul.mp hd with htwo | h157
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow htwo))).elim
    · exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 157)).mp h157
  have hleaf' : ∀ x ∈ L', ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 157 := by
    intro x hx c hc hc2 hd
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact extra_leaf c hc hc2 1 hd
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact extra_leaf c hc hc2 5 hd
      · exact hleaf x hx c hc hc2 hd
  have hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → (2 ^ k * 157 - 1).Prime →
      2 ^ k * 157 - 1 = 313 ∨ 2 ^ k * 157 - 1 = 5023 := by
    intro k hk1 hk7 hp
    interval_cases k <;> first | (left; decide) | (right; decide) | norm_num at hp
  have hfilter : L'.filter (fun x => 157 ∣ x + 1) = insert 313 (insert 5023 R) := by
    ext x
    by_cases hx : x = 313
    · subst x
      simp [L', show 157 ∣ (313 + 1 : ℕ) by decide]
    · by_cases hy : x = 5023
      · subst x
        simp [L', show 157 ∣ (5023 + 1 : ℕ) by decide]
      · simp [L', Q, R, hx, hy]
  have hr313 : 313 ∉ insert 5023 R := by
    simp [R]
  have hr5023 : 5023 ∉ R := Finset.notMem_erase 5023 (Q.erase 313)
  have he : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (157 ^ 2 / (157 ^ 2 - 3)) * (20096 / 20094) := by
    have h := zleaves_two (z := 157) (s := 7) (q0 := 313) (q1 := 5023)
      (by norm_num) (by decide) (by decide) (by decide) hsmall hLp' hleaf'
    rw [hfilter, Finset.prod_insert hr313, Finset.prod_insert hr5023] at h
    norm_num at h ⊢
    linarith
  have hsub : Q ⊆ insert 313 (insert 5023 R) := by
    intro x hx
    by_cases hx313 : x = 313
    · subst x; simp
    · by_cases hx5023 : x = 5023
      · subst x; simp
      · exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx5023, Finset.mem_erase.mpr ⟨hx313, hx⟩⟩))
  have hRsub : R ⊆ L := fun x hx =>
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))).1
  have hleft : ∏ x ∈ Q, β x ≤ (b313 * b5023) * ∏ x ∈ R, β x := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [hb313]; norm_num [b313, b2503]
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · rw [hb5023]; norm_num [b5023]
          · exact (hβ x (hRsub hx)).1)
    rwa [Finset.prod_insert hr313, Finset.prod_insert hr5023, hb313, hb5023, ← mul_assoc] at h
  have hright : ∏ x ∈ R, β x ≤ ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hRsub hx)).1)
      (fun x hx => (hβ x (hRsub hx)).2)
  exact hleft.trans (mul_le_mul_of_nonneg_left (hright.trans he) (by norm_num [b313, b2503, b5023]))

/-- The balance for the repeated prime 157 and the H2 residue of the 2-exponent
cannot hold at a 2-exponent of 22 or more. -/
theorem excludes_large_balance_z157 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 157 ∉ P)
    (E : (2 ^ m + 1) * (1 + 157 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 157 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : False := by
  classical
  have hz : Nat.Prime 157 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 157 ^ e → c ∈ ({157} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({157} : Finset ℕ) := by
    intro c hc h
    rw [Finset.mem_singleton.mp h] at hc
    exact hzP hc
  have hBd := weight_bounds hP
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({157} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight P c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * weight P p ≤ weight P c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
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
      rcases nx7 (z := 157) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · simp [weight, b7, hp]
        <;> norm_num
      · refine far_step (c := 7) (N := 181) (by decide) hfar hwp ?_
        by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
          norm_num [weight, b7, b13, b103, b823, hin, h103]
    by_cases h13 : c = 13
    · subst c
      rcases nx13 (z := 157) (by decide) hpp hd
        (F6 13 (by decide) (by decide) (hcz 13 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b13, hp]
      · refine far_step (c := 13) (N := 883) (by decide) hfar hwp ?_
        by_cases hin : 103 ∈ P <;> norm_num [weight, b13, b103, b823, hin]
    by_cases h31 : c = 31
    · subst c
      exact (hne (by norm_num [weight, hc])).elim
    by_cases h103 : c = 103
    · subst c
      rcases parent103 hpp hodd hd hl with rfl | hfar
      · norm_num [weight, b103]
      · exact far_step (c := 103) (N := 1647) (by decide) hfar hwp
          (by norm_num [weight, b103, b823])
    by_cases h127 : c = 127
    · subst c
      exact far_step (c := 127) (N := 4063) (by decide)
        (nx127 (z := 157) (by decide) hpp hd hl) hwp (by norm_num [weight, b127, hc])
    by_cases h823 : c = 823
    · subst c
      have hfar := fixed_parent_lower hpp hodd (by norm_num : Nat.Prime 823) (by decide) hd
        (F6 823 (by norm_num) (by decide) (hcz 823 hc) p hp) hl (by decide) far823
      exact far_step (c := 823) (N := 258421) (by decide) hfar hwp (by norm_num [weight, b823])
    by_cases h313 : c = 313
    · subst c
      rcases parent313 hpp hodd hd
        (F6 313 (by norm_num) (by decide) (hcz 313 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b313]
      · exact far_step (c := 313) (N := 40063) (by decide) hfar hwp
          (by norm_num [weight, b313, b2503])
    by_cases h2503 : c = 2503
    · subst c
      have hfar := fixed_parent_lower hpp hodd (by norm_num : Nat.Prime 2503) (by decide) hd
        (F6 2503 (by norm_num) (by decide) (hcz 2503 hc) p hp) hl (by decide) far2503
      exact far_step (c := 2503) (N := 20023) (by decide) hfar hwp (by norm_num [weight, b2503])
    by_cases h5023 : c = 5023
    · subst c
      have hfar := fixed_parent_lower hpp hodd (by norm_num : Nat.Prime 5023) (by decide) hd
        (F6 5023 (by norm_num) (by decide) (hcz 5023 hc) p hp) hl (by decide) far5023
      exact far_step (c := 5023) (N := 1285887) (by decide) hfar hwp (by norm_num [weight, b5023])
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h103, h127, h823, h313, h2503, h5023])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight P) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 157 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight P x ∧
      weight P x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight P 3 * weight P 7 * weight P 31 * weight P 127) * (2048 / 2047)
  have h31 : 1 ≤ weight P 31 := by by_cases hin : 31 ∈ P <;> norm_num [weight, hin]
  have h127 : 1 ≤ weight P 127 := by by_cases hin : 127 ∈ P <;> norm_num [weight, b127, hin]
  have h7 : 1 ≤ weight P 7 := by
    by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
      norm_num [weight, b7, b13, b103, b823, hin, h103]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 157 ∣ x + 1), weight P x ≤ C := by
    apply mersenne_bound
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hleaf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨lt_of_lt_of_le zero_lt_one h1, h2⟩
    · exact ⟨by norm_num [weight], h7, h31, h127⟩
  have hZ := leaves157 hL hleaf hβ (by norm_num [weight]) (by norm_num [weight])
  have hC0 : 0 ≤ C := by
    unfold C
    have h3zero : (0 : ℚ) ≤ weight P 3 := by norm_num [weight]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h3zero (zero_le_one.trans h7))
      (zero_le_one.trans h31)) (zero_le_one.trans h127)) (by norm_num)
  have hX : ∏ x ∈ L, weight P x ≤ C * z157LeafBound := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 157 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 157 ^ 3 : ℕ) : ℚ) / ((157 ^ 3 : ℕ) : ℚ)) *
      (C * z157LeafBound) < 2 := by
    by_cases h13 : 13 ∈ P
    · have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
      have hn31 : 31 ∉ P := fun h => kill_7_13_31 hP hz E h3P h5P h7P h13 h
      by_cases h103 : 103 ∈ P
      · have hn127 : 127 ∉ P := fun h => kill_7_13_103_127 hP hz E h3P h5P h7P h13 h103 h
        norm_num [C, weight, b7, b13, b103, b823, z157LeafBound, b313, b2503, b5023, h13, hn31, h103, hn127]
      · by_cases hin : 127 ∈ P <;>
          norm_num [C, weight, b7, b13, b127, z157LeafBound, b313, b2503, b5023, h13, hn31, h103, hin]
    · by_cases hin31 : 31 ∈ P <;> by_cases hin127 : 127 ∈ P <;>
        norm_num [C, weight, b7, b127, z157LeafBound, b313, b2503, b5023, h13, hin31, hin127]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (157 : ℕ)) (le_refl 157) he)
    hC0 (by norm_num [z157LeafBound, b313, b2503, b5023]) (le_refl z157LeafBound) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The z=157 branch of H2 is bounded by 21. -/
theorem h2_z157_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 157)
    (he : n.factorization 157 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 157 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 157 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 157 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 157).mpr rfl).2.2
  have hzP : 157 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({157} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 157)
  exact excludes_large_balance_z157 hP hzP E h4 (by omega) (by omega)

end OMA.Erdos1052Z157

namespace OMA.Erdos1052H2Bounds

def newlyBoundedPrimes : Finset ℕ := {61, 71, 157}
def smallerNinePrimes : Finset ℕ := {23, 37, 41, 53, 79, 83, 97}
def largerNinePrimes : Finset ℕ := {139, 199}

theorem bounded_on_the_three : BoundedOn newlyBoundedPrimes := by
  refine ⟨21, ?_⟩
  intro n hn z _ hz hS he _ _ h4
  simp only [newlyBoundedPrimes, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact OMA.Erdos1052Z61.h2_z61_bound hn hS he h4
  · exact OMA.Erdos1052Z71.h2_z71_bound hn hS he h4
  · exact OMA.Erdos1052Z157.h2_z157_bound hn hS he h4

private theorem bound_on_cover {left right target : Finset ℕ}
    (hl : BoundedOn left) (hr : BoundedOn right) (hcover : target ⊆ left ∪ right) :
    BoundedOn target := by
  obtain ⟨A, hA⟩ := hl
  obtain ⟨B, hB⟩ := hr
  refine ⟨max A B, ?_⟩
  intro n hn z hz hmem hS he h20 h28 h4
  rcases Finset.mem_union.mp (hcover hmem) with hleft | hright
  · exact (hA n hn z hz hleft hS he h20 h28 h4).trans (le_max_left _ _)
  · exact (hB n hn z hz hright hS he h20 h28 h4).trans (le_max_right _ _)

theorem h2_from_nine_cases :
    BoundedOn smallerNinePrimes → BoundedOn largerNinePrimes →
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro hs hl
  exact h2_from_remaining_cases
    (bound_on_cover (target := smallerPrimes) hs bounded_on_the_three (by decide))
    (bound_on_cover (target := largerPrimes) hl bounded_on_the_three (by decide))

end OMA.Erdos1052H2Bounds

namespace OMA.Erdos1052H2Bounds

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (mersenne_small tail_bound)

private theorem next_mersenne {q k : ℕ} (hp : q.Prime) (hexp : q + 1 = 2 ^ k)
    (hlo : 8191 ≤ q) (hne : q ≠ 8191) : 131071 ≤ q := by
  have hk13 : 13 ≤ k := by
    by_contra hc
    have hl : 2 ^ k ≤ 2 ^ (12 : ℕ) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    norm_num at hl
    omega
  have hk17 : 17 ≤ k := by
    by_contra hc
    have hcases : k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · norm_num at hexp
      exact hne (by omega)
    · norm_num at hexp
      have hq : q = 16383 := by omega
      subst q
      norm_num at hp
    · norm_num at hexp
      have hq : q = 32767 := by omega
      subst q
      norm_num at hp
    · norm_num at hexp
      have hq : q = 65535 := by omega
      subst q
      norm_num at hp
  have hl : 2 ^ (17 : ℕ) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hk17
  norm_num at hl
  omega

/-- Separate the first large Mersenne prime, 8191. The remaining tail
starts at 131071, which tightens the previous Mersenne product estimate. -/
theorem mersenne_bound_sharp (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * ((8192 / 8190) * (32768 / 32767)) := by
  classical
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have hh := mersenne_small (hLp q hqL) hk hlt
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hh
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have he : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [he] at h
  let T := L.filter (fun q => ¬ q < 8191)
  have hinT : ∀ q ∈ T, q ∈ L ∧ 8191 ≤ q := by
    intro q hq
    have h := Finset.mem_filter.mp hq
    exact ⟨h.1, by omega⟩
  have hfirst : ∏ q ∈ T.filter (fun q => q = 8191), β q ≤ (8192 / 8190 : ℚ) := by
    by_cases hmem : 8191 ∈ T
    · have he : T.filter (fun q => q = 8191) = {8191} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact And.right
        · rintro rfl
          exact ⟨hmem, rfl⟩
      rw [he, Finset.prod_singleton]
      convert (hLβ 8191 (hinT 8191 hmem).1).2 using 1 <;> norm_num
    · have he : T.filter (fun q => q = 8191) = ∅ := by
        ext q
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hq, rfl⟩
        exact hmem hq
      rw [he, Finset.prod_empty]
      norm_num
  let U := T.filter (fun q => ¬ q = 8191)
  have hU : ∀ q ∈ U, q ∈ L ∧ 131071 ≤ q := by
    intro q hq
    obtain ⟨hqt, hqn⟩ := Finset.mem_filter.mp hq
    obtain ⟨hql, hqlo⟩ := hinT q hqt
    obtain ⟨k,hk⟩ := hLm q hql
    exact ⟨hql, next_mersenne (hLp q hql) hk hqlo hqn⟩
  have htail : ∏ q ∈ U, β q ≤ (32768 / 32767 : ℚ) := by
    have hle : ∏ q ∈ U, β q ≤ ∏ q ∈ U, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hU q hq).1).1.le)
        (fun q hq => (hLβ q (hU q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hU q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hU q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hU q' hq').1
        have hkk : k < k' := by
          by_contra hc
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hpow : 2 ^ (k + 1) ≤ 2 ^ k' :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hpow
        omega)
    exact hle.trans (htb.trans (by norm_num))
  have hT : ∏ q ∈ T, β q ≤ ((8192 / 8190) * (32768 / 32767) : ℚ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun q => q = 8191) β]
    exact mul_le_mul hfirst htail
      (Finset.prod_nonneg fun q hq => (hLβ q (hU q hq).1).1.le) (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β]
  apply mul_le_mul hsmall hT
  · exact Finset.prod_nonneg fun q hq => (hLβ q (hinT q hq).1).1.le
  · have h3 : (0 : ℚ) ≤ β 3 := zero_le_one.trans h1.1
    have h7 : (0 : ℚ) ≤ β 7 := zero_le_one.trans h1.2.1
    have h31 : (0 : ℚ) ≤ β 31 := zero_le_one.trans h1.2.2.1
    have h127 : (0 : ℚ) ≤ β 127 := zero_le_one.trans h1.2.2.2
    positivity

end OMA.Erdos1052H2Bounds

namespace OMA.Erdos1052Z139

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 kill_7_13_103_127 nx7 nx13 nx103 nx127 far_step kept_parent_form
    table_close kk_le)

open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)

private def b823 : ℚ := (824 / 823) * (228794 / 228792)
private def b103 : ℚ := (104 / 103) * b823
private def b127 : ℚ := (128 / 127) * (4064 / 4062)
private def b8863 : ℚ := (8864 / 8863) * (2463914 / 2463912)
private def b277 : ℚ := (278 / 277) * b8863
private def b8893 : ℚ := (8894 / 8893) * (71144 / 71142)
private def b4447 : ℚ := (4448 / 4447) * b8893

private def z139LeafBound : ℚ :=
  (b277 * b4447) * ((139 ^ 3 / (139 ^ 3 - 3)) * ((309136 / 309134) * (8896 / 8894)))

private noncomputable def b13 (P : Finset ℕ) : ℚ := by
  classical
  exact if 103 ∈ P then (14 / 13) * b103 else (14 / 13) * (884 / 882)

private noncomputable def b7 (P : Finset ℕ) : ℚ := by
  classical
  exact if 13 ∈ P then (8 / 7) * b13 P else (8 / 7) * (182 / 180)

private noncomputable def weight (P : Finset ℕ) (p : ℕ) : ℚ := by
  classical
  exact if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 P else
    if p = 13 then b13 P else if p = 31 then (if 31 ∈ P then 16 / 15 else 1) else
    if p = 103 then b103 else if p = 127 then (if 127 ∈ P then b127 else 1) else
    if p = 823 then b823 else if p = 277 then b277 else if p = 4447 then b4447 else
    if p = 8863 then b8863 else if p = 8893 then b8893 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight P p ∧
      weight P p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  classical
  intro p hp
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p
    by_cases h13 : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
      norm_num [weight, b7, b13, b103, b823, h13, h103]
  by_cases h13 : p = 13
  · subst p
    by_cases h103 : 103 ∈ P <;> norm_num [weight, b13, b103, b823, h103]
  by_cases h31 : p = 31
  · subst p; norm_num [weight, hp]
  by_cases h103 : p = 103
  · subst p; norm_num [weight, b103, b823]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127, hp]
  by_cases h823 : p = 823
  · subst p; norm_num [weight, b823]
  by_cases h277 : p = 277
  · subst p; norm_num [weight, b277, b8863]
  by_cases h4447 : p = 4447
  · subst p; norm_num [weight, b4447, b8893]
  by_cases h8863 : p = 8863
  · subst p; norm_num [weight, b8863]
  by_cases h8893 : p = 8893
  · subst p; norm_num [weight, b8893]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h103, if_neg h127, if_neg h823, if_neg h277, if_neg h4447, if_neg h8863, if_neg h8893]
  exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩

private theorem parent103 {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 103 ∣ p + 1)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({139} : Finset ℕ) →
      c ∣ p + 1 → 103 ≤ c) : p = 823 ∨ 1647 ≤ p := by
  have hsmall := nx103 (z := 139) (by decide) hp hd hl
  by_contra h
  push Not at h
  obtain ⟨q, hq⟩ := hd
  have hqlo : 8 ≤ q := by omega
  have hqhi : q ≤ 15 := by omega
  have he : p = 103 * q - 1 := by omega
  rw [he] at hp hodd
  interval_cases q <;> first | omega | (norm_num at hp)

private theorem kept_parent_cases {p c N : ℕ} {near : Finset ℕ}
    (hp : p.Prime) (hodd : p % 2 = 1) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hl : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({139} : Finset ℕ) → t ∣ p + 1 → c ≤ t)
    (hN : N + 1 ≤ 2 * c * (c + 1))
    (hforms : ∀ i j : ℕ, (c * (2 ^ i * 139 ^ j) - 1).Prime →
      c * (2 ^ i * 139 ^ j) - 1 ∈ near ∨ N ≤ c * (2 ^ i * 139 ^ j) - 1) :
    p ∈ near ∨ N ≤ p := by
  rcases kept_parent_form (z := 139) hc hc2 hd hsq hodd hl with ⟨i, j, hij⟩ | hbig
  · have he : p = c * (2 ^ i * 139 ^ j) - 1 := by omega
    rw [he]
    exact hforms i j (he ▸ hp)
  · exact Or.inr (by omega)

private theorem small_forms {c N i0 : ℕ} {near : Finset ℕ}
    (hc : 3 ≤ c) (hcodd : c % 2 = 1) (hN : N + 1 ≤ c * min (2 ^ i0) 278)
    (hsmall : ∀ i : ℕ, i < i0 → (c * 2 ^ i - 1).Prime → c * 2 ^ i - 1 ∈ near) :
    ∀ i j : ℕ, (c * (2 ^ i * 139 ^ j) - 1).Prime →
      c * (2 ^ i * 139 ^ j) - 1 ∈ near ∨ N ≤ c * (2 ^ i * 139 ^ j) - 1 := by
  intro i j hp
  have large : ∀ w : ℕ, min (2 ^ i0) 278 ≤ w → N ≤ c * w - 1 := by
    intro w hw
    have hmul := Nat.mul_le_mul_left c hw
    omega
  by_cases hj : j = 0
  · subst j
    rw [pow_zero, mul_one] at hp ⊢
    by_cases hi : i < i0
    · exact Or.inl (hsmall i hi hp)
    · exact Or.inr (large _ ((min_le_left _ _).trans
        (Nat.pow_le_pow_right (by decide) (show i0 ≤ i by omega))))
  · have hzj : 139 ≤ (139 : ℕ) ^ j := Nat.le_self_pow hj 139
    by_cases hi : i = 0
    · subst i
      rw [pow_zero, one_mul] at hp ⊢
      exfalso
      have hodd : (c * 139 ^ j) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod, hcodd]
        norm_num
      have hbig : 3 * 3 ≤ c * 139 ^ j := Nat.mul_le_mul hc (le_trans (by decide) hzj)
      rcases hp.eq_two_or_odd with h2 | h2 <;> omega
    · have h2i : 2 ≤ (2 : ℕ) ^ i :=
        le_trans (by decide) (Nat.pow_le_pow_right (by decide) (show 1 ≤ i by omega))
      exact Or.inr (large _ ((min_le_right _ _).trans (Nat.mul_le_mul h2i hzj)))

private theorem forms823 :
    ∀ i j : ℕ, (823 * (2 ^ i * 139 ^ j) - 1).Prime →
      823 * (2 ^ i * 139 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      228793 ≤ 823 * (2 ^ i * 139 ^ j) - 1 := by
  apply small_forms (i0 := 9) (by decide) (by decide) (by decide)
  intro i hi hp
  interval_cases i <;> first | decide | (norm_num at hp)

private theorem forms277 :
    ∀ i j : ℕ, (277 * (2 ^ i * 139 ^ j) - 1).Prime →
      277 * (2 ^ i * 139 ^ j) - 1 ∈ ({8863} : Finset ℕ) ∨
      77005 ≤ 277 * (2 ^ i * 139 ^ j) - 1 := by
  apply small_forms (i0 := 9) (by decide) (by decide) (by decide)
  intro i hi hp
  interval_cases i <;> first | decide | (norm_num at hp)

private theorem forms4447 :
    ∀ i j : ℕ, (4447 * (2 ^ i * 139 ^ j) - 1).Prime →
      4447 * (2 ^ i * 139 ^ j) - 1 ∈ ({8893} : Finset ℕ) ∨
      1236265 ≤ 4447 * (2 ^ i * 139 ^ j) - 1 := by
  apply small_forms (i0 := 9) (by decide) (by decide) (by decide)
  intro i hi hp
  interval_cases i <;> first | decide | (norm_num at hp)

private theorem forms8863 :
    ∀ i j : ℕ, (8863 * (2 ^ i * 139 ^ j) - 1).Prime →
      8863 * (2 ^ i * 139 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      2463913 ≤ 8863 * (2 ^ i * 139 ^ j) - 1 := by
  apply small_forms (i0 := 9) (by decide) (by decide) (by decide)
  intro i hi hp
  interval_cases i <;> first | decide | (norm_num at hp)

private theorem forms8893 :
    ∀ i j : ℕ, (8893 * (2 ^ i * 139 ^ j) - 1).Prime →
      8893 * (2 ^ i * 139 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      71143 ≤ 8893 * (2 ^ i * 139 ^ j) - 1 := by
  apply small_forms (i0 := 3) (by decide) (by decide) (by decide)
  intro i hi hp
  interval_cases i <;> first | decide | (norm_num at hp)

/-- After the specified first-fiber primes and the empty beginning of the
second fiber have been removed, bound the remaining repeated-prime leaves. -/
private theorem zleaves_except_set {z s s2 : ℕ} {excluded : Finset ℕ} (hz : z.Prime) (hz5 : 5 ≤ z)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ excluded)
    (hs2 : ∀ k : ℕ, 1 ≤ k → k ≤ s2 → ¬ (2 ^ k * z ^ 2 - 1).Prime) {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) :
    ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ∉ excluded),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) *
        ((((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2)) *
          (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2))) := by
  classical
  have hzpow : ∀ k : ℕ, ¬ z ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  have hform : ∀ x ∈ L.filter (fun x => z ∣ x + 1),
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := z) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hxz
      exact hzpow k hxz
  have hB0 : ∀ x ∈ L, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x hx).1.one_lt.le
  have hu2 : 3 ≤ 2 ^ s2 * z ^ 2 :=
    le_trans (le_trans (by omega : 3 ≤ z) (Nat.le_self_pow (by norm_num) z))
      (Nat.le_mul_of_pos_left (z ^ 2) (pow_pos (by norm_num) s2))
  have key : ∀ T : Finset ℕ,
      (∀ x ∈ T, x ∈ L ∧ x ∉ excluded ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j) →
      ∏ x ∈ T, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) *
          ((((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2)) *
            (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2))) := by
    intro T hT
    have hA : ∏ x ∈ T.filter (fun x => z ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        (z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3) :=
      zleaf_bound (z := z) (by omega) 3 (by norm_num) _ (fun x hx => by
        obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
        obtain ⟨-, -, k, j, hk, hj, hkj⟩ := hT x hx1
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj2 : j ≤ 2 := by omega
        have h3 : z ^ 3 = z ^ j * z ^ (3 - j) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hkj, h3, mul_comm (2 ^ k)] at hzz
        have hd : z ^ (3 - j) ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_left (pow_pos hz.pos j) hzz
        exact hzpow k (dvd_trans (dvd_pow_self z (by omega)) hd))
    have hB2 : ∏ x ∈ (T.filter (fun x => ¬ z ^ 3 ∣ x + 1)).filter (fun x => z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
          ((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2) :=
      fiber_bound (u := 2 ^ s2 * z ^ 2) hu2 _ (fun x hx => by
        obtain ⟨hx1, hz2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx2, hz3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨hxL, -, k, j, hk, hj, hkj⟩ := hT x hx2
        have h1 : 2 ≤ j := by
          by_contra hlt
          have hj1 : j = 1 := by omega
          subst hj1
          rw [hkj, pow_one, pow_two] at hz2
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right hz.pos hz2)
        have h2 : j ≤ 2 := by
          by_contra hgt
          apply hz3
          rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
        have hj2 : j = 2 := by omega
        rw [hj2] at hkj
        have hks : s2 < k := by
          by_contra hle
          have hx' : x = 2 ^ k * z ^ 2 - 1 := by omega
          exact hs2 k hk (by omega) (hx' ▸ (hLp x hxL).1)
        refine ⟨k - s2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]
        congr 2
        omega)
    have hB1 : ∏ x ∈ (T.filter (fun x => ¬ z ^ 3 ∣ x + 1)).filter (fun x => ¬ z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
          ((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2) :=
      fiber_bound (u := 2 ^ s * z)
        (le_trans (by omega : 3 ≤ z) (Nat.le_mul_of_pos_left z (pow_pos (by norm_num) s))) _
        (fun x hx => by
          obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx2, -⟩ := Finset.mem_filter.mp hx1
          obtain ⟨hxL, hxex, k, j, hk, hj, hkj⟩ := hT x hx2
          have hj1 : j = 1 := by
            by_contra hne
            apply hzz
            rw [hkj]
            exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
          rw [hj1, pow_one] at hkj
          have hks : s < k := by
            by_contra hle
            have hx' : x = 2 ^ k * z - 1 := by omega
            apply hxex
            rw [hx']
            exact hs k hk (by omega) (hx' ▸ (hLp x hxL).1)
          refine ⟨k - s, by omega, ?_⟩
          rw [hkj, ← mul_assoc, ← pow_add]
          congr 2
          omega)
    have hn : ∀ S : Finset ℕ, S ⊆ T → (0 : ℚ) ≤ ∏ x ∈ S, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      fun S hS => Finset.prod_nonneg fun x hx => hB0 x (hT x (hS hx)).1
    have h125 : (125 : ℚ) ≤ (z : ℚ) ^ 3 := by
      have h' : 125 ≤ z ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hz5 3)
      exact_mod_cast h'
    have hu2q : (3 : ℚ) ≤ ((2 ^ s2 * z ^ 2 : ℕ) : ℚ) := by exact_mod_cast hu2
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun x => z ^ 3 ∣ x + 1),
      ← Finset.prod_filter_mul_prod_filter_not (T.filter (fun x => ¬ z ^ 3 ∣ x + 1))
        (fun x => z ^ 2 ∣ x + 1)]
    refine mul_le_mul hA (mul_le_mul hB2 hB1 ?_ ?_) ?_ ?_
    · exact hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    · exact div_nonneg (by positivity) (by linarith)
    · exact mul_nonneg
        (hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1))
        (hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1))
    · exact div_nonneg (by positivity) (by linarith)
  exact key _ (fun x hx =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2,
      hform x (Finset.mem_filter.mp hx).1⟩)

private theorem leaves139 {L : Finset ℕ} {β : ℕ → ℚ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 139)
    (hβ : ∀ x ∈ L, 1 ≤ β x ∧ β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1))
    (hb277 : β 277 = b277) (hb4447 : β 4447 = b4447) :
    ∏ x ∈ L.filter (fun x => 139 ∣ x + 1), β x ≤ z139LeafBound := by
  classical
  let Q := L.filter (fun x => 139 ∣ x + 1)
  let S : Finset ℕ := {277, 4447}
  let R := Q.filter (fun x => x ∉ S)
  have hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → (2 ^ k * 139 - 1).Prime →
      2 ^ k * 139 - 1 ∈ S := by
    intro k hk1 hk6 hp
    interval_cases k <;> first | decide | (norm_num at hp)
  have hsmall2 : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ¬ (2 ^ k * 139 ^ 2 - 1).Prime := by
    intro k hk1 hk4
    interval_cases k <;> norm_num
  have he : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (139 ^ 3 / (139 ^ 3 - 3)) * ((309136 / 309134) * (8896 / 8894)) := by
    have h := zleaves_except_set (z := 139) (s := 6) (s2 := 4)
      (by norm_num) (by decide) hsmall hsmall2 hLp hleaf
    change ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ _ at h
    norm_num at h ⊢
    exact h
  have hsub : Q ⊆ S ∪ R := by
    intro x hx
    by_cases hmem : x ∈ S
    · exact Finset.mem_union_left _ hmem
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hmem⟩)
  have hRsub : R ⊆ L := fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have hdis : Disjoint S R := Finset.disjoint_left.mpr (fun x hx hxR =>
    (Finset.mem_filter.mp hxR).2 hx)
  have hleft : ∏ x ∈ Q, β x ≤ (b277 * b4447) * ∏ x ∈ R, β x := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => by
        rcases Finset.mem_union.mp hx with hxS | hxR
        · change x ∈ ({277, 4447} : Finset ℕ) at hxS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
          rcases hxS with rfl | rfl
          · rw [hb277]; norm_num [b277, b8863]
          · rw [hb4447]; norm_num [b4447, b8893]
        · exact (hβ x (hRsub hxR)).1)
    rw [Finset.prod_union hdis] at h
    change _ ≤ (∏ x ∈ ({277, 4447} : Finset ℕ), β x) * ∏ x ∈ R, β x at h
    rwa [Finset.prod_insert (by decide), Finset.prod_singleton, hb277, hb4447] at h
  have hright : ∏ x ∈ R, β x ≤ ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hRsub hx)).1)
      (fun x hx => (hβ x (hRsub hx)).2)
  exact hleft.trans (mul_le_mul_of_nonneg_left (hright.trans he)
    (by norm_num [b277, b8863, b4447, b8893]))

/-- The balance for the repeated prime 139 and the H2 residue of the 2-exponent
cannot hold at a 2-exponent of 22 or more. -/
theorem excludes_large_balance_z139 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 139 ∉ P)
    (E : (2 ^ m + 1) * (1 + 139 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 139 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : False := by
  classical
  have hz : Nat.Prime 139 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 139 ^ e → c ∈ ({139} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({139} : Finset ℕ) := by
    intro c hc h
    rw [Finset.mem_singleton.mp h] at hc
    exact hzP hc
  have hBd := weight_bounds hP
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({139} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight P c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * weight P p ≤ weight P c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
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
      rcases nx7 (z := 139) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7, hp]
      · refine far_step (c := 7) (N := 181) (by decide) hfar hwp ?_
        by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
          norm_num [weight, b7, b13, b103, b823, hin, h103]
    by_cases h13 : c = 13
    · subst c
      rcases nx13 (z := 139) (by decide) hpp hd
        (F6 13 (by decide) (by decide) (hcz 13 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b13, hp]
      · refine far_step (c := 13) (N := 883) (by decide) hfar hwp ?_
        by_cases hin : 103 ∈ P <;> norm_num [weight, b13, b103, b823, hin]
    by_cases h31 : c = 31
    · subst c
      exact (hne (by norm_num [weight, hc])).elim
    by_cases h103 : c = 103
    · subst c
      rcases parent103 hpp hodd hd hl with rfl | hfar
      · norm_num [weight, b103]
      · exact far_step (c := 103) (N := 1647) (by decide) hfar hwp
          (by norm_num [weight, b103, b823])
    by_cases h127 : c = 127
    · subst c
      exact far_step (c := 127) (N := 4063) (by decide)
        (nx127 (z := 139) (by decide) hpp hd hl) hwp (by norm_num [weight, b127, hc])
    by_cases h823 : c = 823
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 823) (by decide) hd
        (F6 823 (by norm_num) (by decide) (hcz 823 hc) p hp) hl (by decide) forms823
      exact far_step (c := 823) (N := 228793) (by decide)
        (hcases.resolve_left (by simp)) hwp (by norm_num [weight, b823])
    by_cases h277 : c = 277
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 277) (by decide) hd
        (F6 277 (by norm_num) (by decide) (hcz 277 hc) p hp) hl (by decide) forms277
      rcases hcases with hnear | hfar
      · rw [Finset.mem_singleton.mp hnear]
        norm_num [weight, b277, b8863]
      · exact far_step (c := 277) (N := 77005) (by decide) hfar hwp (by norm_num [weight, b277, b8863])
    by_cases h4447 : c = 4447
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 4447) (by decide) hd
        (F6 4447 (by norm_num) (by decide) (hcz 4447 hc) p hp) hl (by decide) forms4447
      rcases hcases with hnear | hfar
      · rw [Finset.mem_singleton.mp hnear]
        norm_num [weight, b4447, b8893]
      · exact far_step (c := 4447) (N := 1236265) (by decide) hfar hwp (by norm_num [weight, b4447, b8893])
    by_cases h8863 : c = 8863
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 8863) (by decide) hd
        (F6 8863 (by norm_num) (by decide) (hcz 8863 hc) p hp) hl (by decide) forms8863
      exact far_step (c := 8863) (N := 2463913) (by decide)
        (hcases.resolve_left (by simp)) hwp (by norm_num [weight, b8863])
    by_cases h8893 : c = 8893
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 8893) (by decide) hd
        (F6 8893 (by norm_num) (by decide) (hcz 8893 hc) p hp) hl (by decide) forms8893
      exact far_step (c := 8893) (N := 71143) (by decide)
        (hcases.resolve_left (by simp)) hwp (by norm_num [weight, b8893])
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h103, h127, h823, h277,
      h4447, h8863, h8893])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight P) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 139 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight P x ∧
      weight P x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight P 3 * weight P 7 * weight P 31 * weight P 127) * ((8192 / 8190) * (32768 / 32767))
  have h31 : 1 ≤ weight P 31 := by by_cases hin : 31 ∈ P <;> norm_num [weight, hin]
  have h127 : 1 ≤ weight P 127 := by by_cases hin : 127 ∈ P <;> norm_num [weight, b127, hin]
  have h7 : 1 ≤ weight P 7 := by
    by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
      norm_num [weight, b7, b13, b103, b823, hin, h103]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 139 ∣ x + 1), weight P x ≤ C := by
    apply mersenne_bound_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hleaf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨lt_of_lt_of_le zero_lt_one h1, h2⟩
    · exact ⟨by norm_num [weight], h7, h31, h127⟩
  have hZ := leaves139 hL hleaf hβ (by norm_num [weight]) (by norm_num [weight])
  have hC0 : 0 ≤ C := by
    unfold C
    have h3zero : (0 : ℚ) ≤ weight P 3 := by norm_num [weight]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h3zero (zero_le_one.trans h7))
      (zero_le_one.trans h31)) (zero_le_one.trans h127)) (by norm_num)
  have hX : ∏ x ∈ L, weight P x ≤ C * z139LeafBound := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 139 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 139 ^ 3 : ℕ) : ℚ) / ((139 ^ 3 : ℕ) : ℚ)) *
      (C * z139LeafBound) < 2 := by
    by_cases h13 : 13 ∈ P
    · have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
      have hn31 : 31 ∉ P := fun h => kill_7_13_31 hP hz E h3P h5P h7P h13 h
      by_cases h103 : 103 ∈ P
      · have hn127 : 127 ∉ P := fun h => kill_7_13_103_127 hP hz E h3P h5P h7P h13 h103 h
        norm_num [C, weight, b7, b13, b103, b823, b277, b8863, b4447, b8893, z139LeafBound, h13, hn31, h103, hn127]
      · by_cases hin : 127 ∈ P <;>
          norm_num [C, weight, b7, b13, b277, b8863, b4447, b8893, b127, z139LeafBound, h13, hn31, h103, hin]
    · by_cases hin31 : 31 ∈ P <;> by_cases hin127 : 127 ∈ P <;>
        norm_num [C, weight, b7, b277, b8863, b4447, b8893, b127, z139LeafBound, h13, hin31, hin127]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (139 : ℕ)) (le_refl 139) he)
    hC0 (by norm_num [z139LeafBound, b277, b8863, b4447, b8893]) (le_refl z139LeafBound) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The z=139 branch of H2 is bounded by 21. -/
theorem h2_z139_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 139)
    (he : n.factorization 139 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 139 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 139 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 139 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 139).mpr rfl).2.2
  have hzP : 139 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({139} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 139)
  exact excludes_large_balance_z139 hP hzP E h4 (by omega) (by omega)

end OMA.Erdos1052Z139

namespace OMA.Erdos1052H2Bounds

def largerEightPrimes : Finset ℕ := {199}

theorem bounded_on_139 : BoundedOn ({139} : Finset ℕ) := by
  refine ⟨21, ?_⟩
  intro n hn z _ hz hS he _ _ h4
  have hz' : z = 139 := Finset.mem_singleton.mp hz
  subst z
  exact OMA.Erdos1052Z139.h2_z139_bound hn hS he h4

/-- Eight of the sixteen repeated-prime choices in H2 have bounds of 21.
Bounds for these two remaining finite families complete H2. -/
theorem h2_from_eight_cases :
    BoundedOn smallerNinePrimes → BoundedOn largerEightPrimes →
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro hs hl
  exact h2_from_nine_cases hs
    (bound_on_cover (target := largerNinePrimes) hl bounded_on_139 (by decide))

end OMA.Erdos1052H2Bounds
