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
