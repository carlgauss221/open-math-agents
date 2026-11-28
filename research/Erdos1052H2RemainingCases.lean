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

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

theorem nx31 {z p : ℕ} (hz : 17 ≤ z) (hp : p.Prime) (hd : 31 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 31 ≤ c') :
    p = 61 ∨ 991 ≤ p := by
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h7z : (7 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 32 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) h3z (by decide); omega)
    | (have := hl 5 (by norm_num) (by norm_num) h5z (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) h7z (by decide); omega)

/-- A prime `p` with `61 ∣ p + 1` is at least `487`. -/
theorem nx61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) : 487 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

namespace OMA.Erdos1052Z37

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 lower_kill kill_7_13_31 kill_7_13_103_127 nx7 nx13 nx31 nx61 nx103 nx127 far_step
    kept_parent_form table_close kk_le)

private def b61 : ℚ := (62 / 61) * (488 / 486)
private def b73 : ℚ := (74 / 73) * (9344 / 9342)
private def b103 : ℚ := (104 / 103) * (824 / 822)
private def b127 : ℚ := (128 / 127) * (4064 / 4062)
private def z37LeafBound : ℚ :=
  (37 ^ 3 / (37 ^ 3 - 3)) * ((1401856 / 1401854) * (37888 / 37886))

private noncomputable def b13 (P : Finset ℕ) : ℚ := by
  classical
  exact (14 / 13) * (if 103 ∈ P then b103 else 1664 / 1662)

private noncomputable def b7 (P : Finset ℕ) : ℚ := by
  classical
  exact (8 / 7) * (if 13 ∈ P then b13 P else 182 / 180)

private noncomputable def b31 (P : Finset ℕ) : ℚ := by
  classical
  exact (32 / 31) * (if 61 ∈ P then b61 else 992 / 990)

private noncomputable def weight (P : Finset ℕ) (p : ℕ) : ℚ := by
  classical
  exact if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 P else
    if p = 13 then b13 P else if p = 31 then (if 31 ∈ P then b31 P else 1) else
    if p = 61 then b61 else if p = 73 then (if 73 ∈ P then b73 else 1) else
    if p = 103 then b103 else if p = 127 then (if 127 ∈ P then b127 else 1) else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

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
      norm_num [weight, b7, b13, b103, h13, h103]
  by_cases h13 : p = 13
  · subst p
    by_cases h103 : 103 ∈ P <;> norm_num [weight, b13, b103, h103]
  by_cases h31 : p = 31
  · subst p
    by_cases h61 : 61 ∈ P <;> norm_num [weight, b31, b61, hp, h61]
  by_cases h61 : p = 61
  · subst p; norm_num [weight, b61]
  by_cases h73 : p = 73
  · subst p; norm_num [weight, b73, hp]
  by_cases h103 : p = 103
  · subst p; norm_num [weight, b103]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127, hp]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h61, if_neg h73, if_neg h103, if_neg h127]
  exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩

private theorem parent13 {p : ℕ} (hp : p.Prime)
    (hd : 13 ∣ p + 1) (hsq : ¬ 13 * 13 ∣ p + 1)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({37} : Finset ℕ) →
      c ∣ p + 1 → 13 ≤ c)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h17 : ¬ 17 ∣ p + 1)
    (h43 : ¬ 43 ∣ p + 1) : p = 103 ∨ 1663 ≤ p := by
  rcases nx13 (z := 37) (by decide) hp hd hsq hl with h | hfar
  · exact Or.inl h
  right
  by_contra hn
  obtain ⟨k, hk⟩ := hd
  have hklo : 68 ≤ k := by omega
  have hkhi : k ≤ 127 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;>
    first
    | (norm_num at hp; done)
    | exact h3 (by decide)
    | exact h5 (by decide)
    | exact h17 (by decide)
    | exact h43 (by decide)

private theorem far73 (i j : ℕ) (hp : (73 * (2 ^ i * 37 ^ j) - 1).Prime) :
    9343 ≤ 73 * (2 ^ i * 37 ^ j) - 1 := by
  by_cases h : 128 ≤ 2 ^ i * 37 ^ j
  · omega
  have hi : i ≤ 6 := by
    by_contra hn
    have hi' : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have hlo : 2 ^ i ≤ 2 ^ i * 37 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
    norm_num at hi'
    omega
  have hj : j ≤ 1 := by
    by_contra hn
    have hj' : 37 ^ 2 ≤ 37 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have hlo : 37 ^ j ≤ 2 ^ i * 37 ^ j := Nat.le_mul_of_pos_left _ (by positivity)
    norm_num at hj'
    omega
  interval_cases i <;> interval_cases j <;> norm_num at hp

private theorem parent73 {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 73 ∣ p + 1) (hsq : ¬ 73 * 73 ∣ p + 1)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({37} : Finset ℕ) →
      c ∣ p + 1 → 73 ≤ c) : 9343 ≤ p := by
  rcases kept_parent_form (z := 37) (by norm_num : Nat.Prime 73) (by decide) hd hsq hodd hl with
    ⟨i, j, hij⟩ | hbig
  · have he : p = 73 * (2 ^ i * 37 ^ j) - 1 := by omega
    rw [he]
    exact far73 i j (he ▸ hp)
  · omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (zleaves_except2)

private theorem leaves37 {L : Finset ℕ} {β : ℕ → ℚ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 37)
    (hβ : ∀ x ∈ L, 1 ≤ β x ∧ β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1))
    (hb : 1 ≤ β 73) :
    ∏ x ∈ L.filter (fun x => 37 ∣ x + 1), β x ≤ β 73 * z37LeafBound := by
  classical
  let Q := L.filter (fun x => 37 ∣ x + 1)
  let R := Q.erase 73
  have hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → (2 ^ k * 37 - 1).Prime →
      2 ^ k * 37 - 1 = 73 := by
    intro k hk1 hk10 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hsmall2 : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → ¬ (2 ^ k * 37 ^ 2 - 1).Prime := by
    intro k hk1 hk7
    interval_cases k <;> norm_num
  have hfilter : (L.filter (fun x => 37 ∣ x + 1)).filter (fun x => ¬ x = 73) = R := by
    ext x
    simp [Q, R, and_comm]
  have he : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (37 ^ 3 / (37 ^ 3 - 3)) * ((1401856 / 1401854) * (37888 / 37886)) := by
    have h := zleaves_except2 (z := 37) (s := 10) (s2 := 10) (q0 := 73)
      (by norm_num) (by decide) hsmall hsmall2 hLp hleaf
    rw [hfilter] at h
    norm_num at h ⊢
    exact h
  have hsub : Q ⊆ insert 73 R := by
    intro x hx
    by_cases heq : x = 73
    · subst x; simp
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hx⟩)
  have hRsub : R ⊆ L := fun x hx => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
  have hleft : ∏ x ∈ Q, β x ≤ β 73 * ∏ x ∈ R, β x := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hb
        · exact (hβ x (hRsub hx)).1)
    rwa [Finset.prod_insert (Finset.notMem_erase 73 Q)] at h
  have hright : ∏ x ∈ R, β x ≤ ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hRsub hx)).1)
      (fun x hx => (hβ x (hRsub hx)).2)
  exact hleft.trans (mul_le_mul_of_nonneg_left (hright.trans he) (zero_le_one.trans hb))

/-- When the odd repeated prime is 37, the H2 balance is impossible
with a 2-exponent of at least 22. -/
theorem excludes_large_balance_z37 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 37 ∉ P)
    (E : (2 ^ m + 1) * (1 + 37 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 37 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : False := by
  classical
  have hz : Nat.Prime 37 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 37 ^ e → c ∈ ({37} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({37} : Finset ℕ) := by
    intro c hc h
    rw [Finset.mem_singleton.mp h] at hc
    exact hzP hc
  have hn17 : 17 ∉ P := fun h => by
    have hbad := h3src 17 h (by decide)
    omega
  have hn11 : 11 ∉ P := fun h => by
    have hbad := h3src 11 h (by decide)
    omega
  have hn43 : 43 ∉ P := fun h =>
    hn11 (F1 11 (by decide) (by decide) (by decide) 43 h (by decide))
  have hBd := weight_bounds hP
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({37} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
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
      rcases nx7 (z := 37) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7, hp]
      · refine far_step (c := 7) (N := 181) (by decide) hfar hwp ?_
        by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
          norm_num [weight, b7, b13, b103, hin, h103]
    by_cases h13 : c = 13
    · subst c
      have hn3 : ¬ 3 ∣ p + 1 := by
        intro hd3
        have h5 := h3src p hp hd3
        subst p
        norm_num at hd
      have hd17 : ¬ 17 ∣ p + 1 := fun hd' =>
        hn17 (F1 17 (by decide) (by decide) (by decide) p hp hd')
      have hd43 : ¬ 43 ∣ p + 1 := fun hd' =>
        hn43 (F1 43 (by decide) (by decide) (by decide) p hp hd')
      rcases parent13 hpp hd (F6 13 (by decide) (by decide) (hcz 13 hc) p hp)
          hl hn3 (h5no p hp) hd17 hd43 with rfl | hfar
      · norm_num [weight, b13, hp]
      · refine far_step (c := 13) (N := 1663) (by decide) hfar hwp ?_
        by_cases hin : 103 ∈ P <;> norm_num [weight, b13, b103, hin]
    by_cases h31 : c = 31
    · subst c
      rcases nx31 (z := 37) (by decide) hpp hd hl with rfl | hfar
      · norm_num [weight, b31, hc, hp]
      · refine far_step (c := 31) (N := 991) (by decide) hfar hwp ?_
        by_cases h61 : 61 ∈ P <;> norm_num [weight, b31, b61, hc, h61]
    by_cases h61 : c = 61
    · subst c
      exact far_step (c := 61) (N := 487) (by decide) (nx61 hpp hd) hwp
        (by norm_num [weight, b61])
    by_cases h73 : c = 73
    · subst c
      have hfar := parent73 hpp hodd hd (F6 73 (by decide) (by decide) (hcz 73 hc) p hp) hl
      exact far_step (c := 73) (N := 9343) (by decide) hfar hwp
        (by norm_num [weight, b73, hc])
    by_cases h103 : c = 103
    · subst c
      exact far_step (c := 103) (N := 823) (by decide)
        (nx103 (z := 37) (by decide) hpp hd hl) hwp (by norm_num [weight, b103])
    by_cases h127 : c = 127
    · subst c
      exact far_step (c := 127) (N := 4063) (by decide)
        (nx127 (z := 37) (by decide) hpp hd hl) hwp (by norm_num [weight, b127, hc])
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h61, h73, h103, h127])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight P) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 37 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight P x ∧
      weight P x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight P 3 * weight P 7 * weight P 31 * weight P 127) *
    ((8192 / 8190) * (32768 / 32767))
  let D := weight P 73 * z37LeafBound
  have hw31 : 1 ≤ weight P 31 := by
    by_cases hin : 31 ∈ P <;> by_cases h61 : 61 ∈ P <;> norm_num [weight, b31, b61, hin, h61]
  have hw73 : 1 ≤ weight P 73 := by by_cases hin : 73 ∈ P <;> norm_num [weight, b73, hin]
  have hw127 : 1 ≤ weight P 127 := by by_cases hin : 127 ∈ P <;> norm_num [weight, b127, hin]
  have hw7 : 1 ≤ weight P 7 := by
    by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;>
      norm_num [weight, b7, b13, b103, hin, h103]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 37 ∣ x + 1), weight P x ≤ C := by
    apply OMA.Erdos1052H2Bounds.mersenne_bound_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hleaf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨lt_of_lt_of_le zero_lt_one h1, h2⟩
    · exact ⟨by norm_num [weight], hw7, hw31, hw127⟩
  have hZ : ∏ x ∈ L.filter (fun x => 37 ∣ x + 1), weight P x ≤ D := leaves37 hL hleaf hβ hw73
  have hC0 : 0 ≤ C := by
    unfold C
    have hw3 : (0 : ℚ) ≤ weight P 3 := by norm_num [weight]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hw3 (zero_le_one.trans hw7))
      (zero_le_one.trans hw31)) (zero_le_one.trans hw127)) (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg (zero_le_one.trans hw73) (by norm_num [z37LeafBound])
  have hX : ∏ x ∈ L, weight P x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 37 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 37 ^ 3 : ℕ) : ℚ) / ((37 ^ 3 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    by_cases h13 : 13 ∈ P
    · have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
      have hn31 : 31 ∉ P := fun h => kill_7_13_31 hP hz E h3P h5P h7P h13 h
      by_cases h103 : 103 ∈ P
      · have hn127 : 127 ∉ P := fun h => kill_7_13_103_127 hP hz E h3P h5P h7P h13 h103 h
        have hn73 : 73 ∉ P := by
          intro h73
          have hS : ({3, 5, 7, 13, 73, 103} : Finset ℕ) ⊆ P := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          exact lower_kill hP hz E hS (by norm_num [Finset.prod_insert, Finset.prod_singleton])
        norm_num [C, D, weight, b7, b13, b103, z37LeafBound, h13, hn31, h103, hn127, hn73]
      · by_cases h127 : 127 ∈ P
        · have hn73 : 73 ∉ P := by
            intro h73
            have hS : ({3, 5, 7, 13, 73, 127} : Finset ℕ) ⊆ P := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
            exact lower_kill hP hz E hS (by norm_num [Finset.prod_insert, Finset.prod_singleton])
          norm_num [C, D, weight, b7, b13, b127, z37LeafBound, h13, hn31, h103, h127, hn73]
        · by_cases h73 : 73 ∈ P <;>
            norm_num [C, D, weight, b7, b13, b73, z37LeafBound, h13, hn31, h103, h127, h73]
    · by_cases h31 : 31 ∈ P <;> by_cases h61 : 61 ∈ P <;> by_cases h73 : 73 ∈ P <;>
        by_cases h127 : 127 ∈ P <;>
        norm_num [C, D, weight, b7, b31, b61, b73, b127, z37LeafBound, h13, h31, h61, h73, h127]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (37 : ℕ)) (le_refl 37) he)
    hC0 hD0 (le_refl D) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The z = 37 part of H2 has 2-exponent at most 21. -/
theorem h2_z37_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 37)
    (he : n.factorization 37 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 37 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 37 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hzP : 37 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({37} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 37)
  have hfact : 2 ≤ n.factorization 37 :=
    (Nat.Prime.pow_dvd_iff_le_factorization hz h.2.ne').mp
      ((hS 37).mpr rfl).2.2
  exact excludes_large_balance_z37 hP hzP E h4 (by omega) (by omega)

end OMA.Erdos1052Z37

namespace OMA.Erdos1052Z83

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill setup5)

theorem lower_prod_cutoff {m e z cutoff : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P)
    (hcut : (2 : ℚ) ≤ (1 + 1 / (cutoff : ℚ)) * ∏ p ∈ S, (1 + 1 / (p : ℚ))) :
    ∀ p ∈ P, p ∉ S → cutoff < p := by
  intro p hp hps
  by_contra! hle
  have hpos : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
  have hleq : (p : ℚ) ≤ cutoff := by exact_mod_cast hle
  have hprod : (0 : ℚ) ≤ ∏ q ∈ S, (1 + 1 / (q : ℚ)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  refine lower_kill hP hz E (Finset.insert_subset_iff.mpr ⟨hp, hS⟩) ?_
  rw [Finset.prod_insert hps]
  have hterm : (1 : ℚ) + 1 / (cutoff : ℚ) ≤ 1 + 1 / (p : ℚ) := by
    linarith [one_div_le_one_div_of_le hpos hleq]
  exact hcut.trans (mul_le_mul_of_nonneg_right hterm hprod)

/-- If 661 and 823 are simple, all other simple primes below 10036 are forced. -/
theorem z83_anchor_cutoff {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 83 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 83 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (h661 : 661 ∈ P) (h823 : 823 ∈ P) :
    ∀ p ∈ P, p ≤ 10035 → p ∈ ({3, 5, 7, 13, 103, 331, 661, 823} : Finset ℕ) := by
  have hz : Nat.Prime 83 := by norm_num
  obtain ⟨h3, h5, -, -⟩ := setup5 hP hz (by decide) E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ 83 ^ e → c ∈ ({83} : Finset ℕ) :=
    fun c hc hd =>
      Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have h103 := F1 103 (by norm_num) (by decide) (by decide) 823 h823 (by decide)
  have h13 := F1 13 (by norm_num) (by decide) (by decide) 103 h103 (by decide)
  have h7 := F1 7 (by norm_num) (by decide) (by decide) 13 h13 (by decide)
  have h331 := F1 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  let S : Finset ℕ := {3, 5, 7, 13, 103, 331, 661, 823}
  have hS : S ⊆ P := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hn : (2 : ℚ) ≤ (1 + 1 / (10035 : ℚ)) * ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
    simp [S, Finset.prod_insert, Finset.prod_singleton]
    norm_num
  intro p hp hle
  by_contra hne
  exact (not_lt_of_ge hle) (lower_prod_cutoff hP hz E hS hn p hp hne)

end OMA.Erdos1052Z83

namespace OMA.Erdos1052Z83

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B kernel_balance_one two_pow_mul_pow_of_odd_primes_eq
    fiber_bound zleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kept_parent_form far_of_small far_step table_close kk_le)

private def B (c : ℕ) : ℚ := ((c : ℚ) + 1) / ((c : ℚ) - 1)
private def cap (c N : ℕ) : ℚ := (1 + 1 / (c : ℚ)) * B N

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
  if p = 7 then (8 / 7) * ((14 / 13) * ((104 / 103) * cap 823 842751)) else
  if p = 13 then (14 / 13) * ((104 / 103) * cap 823 842751) else
  if p = 103 then (104 / 103) * cap 823 842751 else
  if p = 331 then (332 / 331) * cap 661 338431 else
  if p = 661 then cap 661 338431 else if p = 823 then cap 823 842751 else
  if p = 219451 then cap 219451 1755607 else if p = 21247 then cap 21247 2719615 else
  if p = 84991 then cap 84991 10878847 else if p = 131071 then cap 131071 4194271 else
  B p

private theorem weight_bounds (p : ℕ) (hp : 2 ≤ p) : 1 + 1 / (p : ℚ) ≤ weight p ∧
    weight p ≤ B p := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight, cap, B]
  by_cases h5 : p = 5
  · subst p; norm_num [weight, cap, B]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, cap, B]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, cap, B]
  by_cases h103 : p = 103
  · subst p; norm_num [weight, cap, B]
  by_cases h331 : p = 331
  · subst p; norm_num [weight, cap, B]
  by_cases h661 : p = 661
  · subst p; norm_num [weight, cap, B]
  by_cases h823 : p = 823
  · subst p; norm_num [weight, cap, B]
  by_cases h219451 : p = 219451
  · subst p; norm_num [weight, cap, B]
  by_cases h21247 : p = 21247
  · subst p; norm_num [weight, cap, B]
  by_cases h84991 : p = 84991
  · subst p; norm_num [weight, cap, B]
  by_cases h131071 : p = 131071
  · subst p; norm_num [weight, cap, B]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h103, if_neg h331,
    if_neg h661, if_neg h823, if_neg h219451, if_neg h21247, if_neg h84991, if_neg h131071]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem exponent_bounds {c k i j : ℕ} (hk : 2 ^ k ≤ 83 ^ 2)
    (h : c * (2 ^ i * 83 ^ j) - 1 < c * 2 ^ k - 1) :
    (i < k ∧ j < 2) ∧ 2 ^ i * 83 ^ j < 2 ^ k := by
  have hw : 2 ^ i * 83 ^ j < 2 ^ k := by
    by_contra! hn
    have := Nat.mul_le_mul_left c hn
    omega
  refine ⟨⟨?_, ?_⟩, hw⟩
  · by_contra! hi
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    have h3 := Nat.mul_le_mul h2 (Nat.one_le_pow j 83 (by decide))
    omega
  · by_contra! hj
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 83) hj
    have h3 := Nat.mul_le_mul (Nat.one_le_pow i 2 (by decide)) h2
    omega

private theorem pure823 (i j : ℕ) (hp : (823 * (2 ^ i * 83 ^ j) - 1).Prime) :
    842751 ≤ 823 * (2 ^ i * 83 ^ j) - 1 := by
  by_contra! hn
  obtain ⟨⟨hi, hj⟩, h⟩ := exponent_bounds (c := 823) (k := 10)
    (by decide) hn
  interval_cases j
  · interval_cases i <;> norm_num at hp
  · have hi' : i < 4 := by
      by_contra! hi'
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hi'
      norm_num at h this
      omega
    interval_cases i <;> norm_num at hp

private theorem pure661 (i j : ℕ) (hp : (661 * (2 ^ i * 83 ^ j) - 1).Prime) :
    661 * (2 ^ i * 83 ^ j) - 1 = 1321 ∨ 661 * (2 ^ i * 83 ^ j) - 1 = 219451 ∨
      338431 ≤ 661 * (2 ^ i * 83 ^ j) - 1 := by
  by_cases hfar : 338431 ≤ 661 * (2 ^ i * 83 ^ j) - 1
  · exact Or.inr (Or.inr hfar)
  have hn : 661 * (2 ^ i * 83 ^ j) - 1 < 661 * 2 ^ 9 - 1 := by omega
  obtain ⟨⟨hi, hj⟩, h⟩ := exponent_bounds (c := 661) (k := 9)
    (by decide) hn
  interval_cases j
  · interval_cases i <;> first | decide | (norm_num at hp)
  · have hi' : i < 3 := by
      by_contra! hi'
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hi'
      norm_num at h this
      omega
    interval_cases i <;> first | decide | (norm_num at hp)

private theorem pure219451 :
    ∀ i j : ℕ, (219451 * (2 ^ i * 83 ^ j) - 1).Prime →
      1755607 ≤ 219451 * (2 ^ i * 83 ^ j) - 1 := by
  apply far_of_small (i0 := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem pure21247 :
    ∀ i j : ℕ, (21247 * (2 ^ i * 83 ^ j) - 1).Prime →
      2719615 ≤ 21247 * (2 ^ i * 83 ^ j) - 1 := by
  apply far_of_small (i0 := 7) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem pure84991 :
    ∀ i j : ℕ, (84991 * (2 ^ i * 83 ^ j) - 1).Prime →
      10878847 ≤ 84991 * (2 ^ i * 83 ^ j) - 1 := by
  apply far_of_small (i0 := 7) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem pure131071 :
    ∀ i j : ℕ, (131071 * (2 ^ i * 83 ^ j) - 1).Prime →
      4194271 ≤ 131071 * (2 ^ i * 83 ^ j) - 1 := by
  apply far_of_small (i0 := 5) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem parent_lower {p c N : ℕ} (hp : p.Prime)
    (hform : (∃ i j : ℕ, p + 1 = c * (2 ^ i * 83 ^ j)) ∨ 2 * c * (c + 1) ≤ p + 1)
    (hN : N + 1 ≤ 2 * c * (c + 1))
    (hpure : ∀ i j : ℕ, (c * (2 ^ i * 83 ^ j) - 1).Prime →
      N ≤ c * (2 ^ i * 83 ^ j) - 1) : N ≤ p := by
  rcases hform with ⟨i, j, h⟩ | h
  · have he : p = c * (2 ^ i * 83 ^ j) - 1 := by omega
    exact he ▸ hpure i j (he ▸ hp)
  · omega

private theorem product_head_tail {Q S : Finset ℕ} {β : ℕ → ℚ} {C : ℚ}
    (hQ : ∀ q ∈ Q, 0 ≤ β q) (hS : ∀ q ∈ S, 1 ≤ β q)
    (hC : ∏ q ∈ Q.filter (fun q => q ∉ S), β q ≤ C) :
    ∏ q ∈ Q, β q ≤ (∏ q ∈ S, β q) * C := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Q (fun q => q ∈ S)]
  have hsub : Q.filter (fun q => q ∈ S) ⊆ S := fun _ hq => (Finset.mem_filter.mp hq).2
  exact mul_le_mul (Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
    (fun q hq => hQ q (Finset.mem_filter.mp hq).1) (fun q hq _ => hS q hq))
    hC (Finset.prod_nonneg fun q hq => hQ q (Finset.mem_filter.mp hq).1)
    (Finset.prod_nonneg fun q hq => zero_le_one.trans (hS q hq))

private theorem bound_fiber_tail {Q : Finset ℕ} {β : ℕ → ℚ} {s u : ℕ}
    (hβ : ∀ p, 2 ≤ p → 1 ≤ β p ∧ β p ≤ B p) (hu : 3 ≤ 2 ^ s * u)
    (hQ : ∀ q ∈ Q, q.Prime ∧ ∃ k, s < k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, β q ≤ ((2 ^ s * u : ℕ) : ℚ) / (((2 ^ s * u : ℕ) : ℚ) - 2) := by
  refine (Finset.prod_le_prod
    (fun q hq => zero_le_one.trans (hβ q (hQ q hq).1.two_le).1)
    (fun q hq => (hβ q (hQ q hq).1.two_le).2)).trans ?_
  refine fiber_bound hu Q fun q hq => ?_
  obtain ⟨k, hk, he⟩ := (hQ q hq).2
  refine ⟨k - s, by omega, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  exact he

private theorem weight_ge_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ weight q := by
  have h : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  exact (le_add_of_nonneg_right h).trans (weight_bounds q hq).1

private theorem finite_fiber_product {Q S : Finset ℕ} {β : ℕ → ℚ} {s u : ℕ}
    (hβ : ∀ p, 2 ≤ p → 1 ≤ β p ∧ β p ≤ B p) (hu : 3 ≤ 2 ^ s * u)
    (hP : ∀ q ∈ Q, q.Prime) (hQ : ∀ q ∈ Q, ∃ k, q + 1 = 2 ^ k * u)
    (hS : ∀ q ∈ S, 2 ≤ q)
    (hsmall : ∀ q ∈ Q, ∀ k ≤ s, q + 1 = 2 ^ k * u → q ∈ S) :
    ∏ q ∈ Q, β q ≤
      (∏ q ∈ S, β q) * (((2 ^ s * u : ℕ) : ℚ) / (((2 ^ s * u : ℕ) : ℚ) - 2)) := by
  refine product_head_tail (fun q hq => zero_le_one.trans (hβ q (hP q hq).two_le).1)
    (fun q hq => (hβ q (hS q hq)).1) (bound_fiber_tail hβ hu ?_)
  intro q hq
  obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp hq
  obtain ⟨k, he⟩ := hQ q hmem
  refine ⟨hP q hmem, k, ?_, he⟩
  by_contra! hk
  exact hnot (hsmall q hmem k hk he)

private theorem mersenne_small31 {q k : ℕ} (hp : q.Prime)
    (hk : k ≤ 30) (he : q + 1 = 2 ^ k * 1) :
    q ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ) := by
  have hf : q = 2 ^ k - 1 := by omega
  rw [hf] at hp ⊢
  interval_cases k <;> first | decide | norm_num at hp

private theorem fiber83_small {q k : ℕ} (hp : q.Prime)
    (hk : k ≤ 13) (he : q + 1 = 2 ^ k * 83) :
    q ∈ ({331, 1327, 21247, 84991} : Finset ℕ) := by
  have hf : q = 2 ^ k * 83 - 1 := by omega
  rw [hf] at hp ⊢
  interval_cases k <;> first | decide | norm_num at hp

private theorem fiber83_sq_small {q k : ℕ} (hp : q.Prime)
    (hk : k ≤ 9) (he : q + 1 = 2 ^ k * 6889) :
    q ∈ ({220447} : Finset ℕ) := by
  have hf : q = 2 ^ k * 6889 - 1 := by omega
  rw [hf] at hp ⊢
  interval_cases k <;> first | decide | norm_num at hp

private def mersenneCap : ℚ :=
  weight 3 * (weight 7 * (weight 131071 * weight 524287)) * (1073741824 / 1073741822)

private def firstCap : ℚ :=
  weight 331 * (weight 21247 * weight 84991) * (679936 / 679934)

private def secondCap : ℚ :=
  weight 220447 * (3527168 / 3527166)

private def leafCap : ℚ :=
  mersenneCap * (firstCap * (secondCap * (571787 / 571784)))

private def fiberCap (β : ℕ → ℚ) (M0 F0 : Finset ℕ) : ℚ :=
  ((∏ q ∈ M0, β q) * (1073741824 / 1073741822)) *
    (((∏ q ∈ F0, β q) * (679936 / 679934)) *
      ((β 220447 * (3527168 / 3527166)) * (571787 / 571784)))

private theorem four_fiber_product {L M0 F0 : Finset ℕ} {β : ℕ → ℚ}
    (hβ : ∀ q, 2 ≤ q → 1 ≤ β q ∧ β q ≤ B q)
    (hP : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 83)
    (hM0 : ∀ q ∈ L, q ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ) → q ∈ M0)
    (hF0 : ∀ q ∈ L, q ∈ ({331, 1327, 21247, 84991} : Finset ℕ) → q ∈ F0)
    (hMm : ∀ q ∈ M0, 2 ≤ q) (hFf : ∀ q ∈ F0, 2 ≤ q) :
    ∏ q ∈ L, β q ≤ fiberCap β M0 F0 := by
  classical
  have hshape : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ q + 1 = 2 ^ k * 83 ^ j := by
    intro q hq
    obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : q + 1 ≠ 0) (hleaf q hq)
    refine ⟨k, j, ?_, he⟩
    by_contra! hn
    have hzero : k = 0 := by omega
    subst k
    rw [pow_zero, one_mul] at he
    have hqodd := (hP q hq).1.eq_two_or_odd.resolve_left (hP q hq).2
    have hjodd : 83 ^ j % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    omega
  choose! K J hKJ using hshape
  let M := L.filter (fun q => J q = 0)
  let R := L.filter (fun q => ¬ J q = 0)
  let F := R.filter (fun q => J q = 1)
  let S := R.filter (fun q => ¬ J q = 1)
  let G := S.filter (fun q => J q = 2)
  let T := S.filter (fun q => ¬ J q = 2)
  have hM : M ⊆ L := Finset.filter_subset _ _
  have hR : R ⊆ L := Finset.filter_subset _ _
  have hF : F ⊆ L := (Finset.filter_subset _ _ : F ⊆ R).trans hR
  have hS : S ⊆ L := (Finset.filter_subset _ _ : S ⊆ R).trans hR
  have hG : G ⊆ L := (Finset.filter_subset _ _ : G ⊆ S).trans hS
  have hT : T ⊆ L := (Finset.filter_subset _ _ : T ⊆ S).trans hS
  have hm : ∏ q ∈ M, β q ≤ (∏ q ∈ M0, β q) * (1073741824 / 1073741822) := by
    have h := finite_fiber_product (Q := M) (S := M0) (s := 30) (u := 1) hβ
      (by decide) (fun q hq => (hP q (hM hq)).1)
      (fun q hq => by
        have he := (hKJ q (hM hq)).2
        rw [(Finset.mem_filter.mp hq).2, pow_zero] at he
        exact ⟨K q, he⟩)
      hMm (fun q hq k hk he => hM0 q (hM hq) (mersenne_small31 (hP q (hM hq)).1 hk he))
    exact h.trans (by norm_num)
  have hf : ∏ q ∈ F, β q ≤ (∏ q ∈ F0, β q) * (679936 / 679934) := by
    have h := finite_fiber_product (Q := F) (S := F0) (s := 13) (u := 83) hβ
      (by decide) (fun q hq => (hP q (hF hq)).1)
      (fun q hq => by
        have he := (hKJ q (hF hq)).2
        rw [(Finset.mem_filter.mp hq).2, pow_one] at he
        exact ⟨K q, he⟩)
      hFf (fun q hq k hk he => hF0 q (hF hq) (fiber83_small (hP q (hF hq)).1 hk he))
    exact h.trans (by norm_num)
  have hg : ∏ q ∈ G, β q ≤ β 220447 * (3527168 / 3527166) := by
    have h := finite_fiber_product (Q := G) (S := {220447}) (s := 9) (u := 6889) hβ
      (by decide) (fun q hq => (hP q (hG hq)).1)
      (fun q hq => by
        have he := (hKJ q (hG hq)).2
        rw [(Finset.mem_filter.mp hq).2] at he
        exact ⟨K q, he⟩)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; decide)
      (fun q hq k hk he => fiber83_sq_small (hP q (hG hq)).1 hk he)
    exact h.trans (by norm_num [Finset.prod_singleton])
  have ht : ∏ q ∈ T, β q ≤ (571787 / 571784 : ℚ) := by
    have h := Finset.prod_le_prod
      (fun q hq => zero_le_one.trans (hβ q (hP q (hT hq)).1.two_le).1)
      (fun q hq => (hβ q (hP q (hT hq)).1.two_le).2)
    refine h.trans ?_
    have htail := zleaf_bound (z := 83) (by decide) 3 (by decide) T (fun q hq => by
      obtain ⟨hqS, h2⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hqS
      obtain ⟨_, h0⟩ := Finset.mem_filter.mp hqR
      exact ⟨K q, J q, (hKJ q (hT hq)).1, by omega, (hKJ q (hT hq)).2⟩)
    norm_num [B] at htail ⊢
    exact htail
  have hp (Q : Finset ℕ) (hQL : Q ⊆ L) : 0 ≤ ∏ q ∈ Q, β q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (hβ q (hP q (hQL hq)).1.two_le).1
  have hmr : (∏ q ∈ M, β q) * (∏ q ∈ R, β q) = ∏ q ∈ L, β q :=
    Finset.prod_filter_mul_prod_filter_not L (fun q => J q = 0) β
  have hfs : (∏ q ∈ F, β q) * (∏ q ∈ S, β q) = ∏ q ∈ R, β q :=
    Finset.prod_filter_mul_prod_filter_not R (fun q => J q = 1) β
  have hgt : (∏ q ∈ G, β q) * (∏ q ∈ T, β q) = ∏ q ∈ S, β q :=
    Finset.prod_filter_mul_prod_filter_not S (fun q => J q = 2) β
  have hm0 : 0 ≤ ∏ q ∈ M0, β q := Finset.prod_nonneg fun q hq => zero_le_one.trans (hβ q (hMm q hq)).1
  have hf0 : 0 ≤ ∏ q ∈ F0, β q := Finset.prod_nonneg fun q hq => zero_le_one.trans (hβ q (hFf q hq)).1
  rw [← hmr, ← hfs, ← hgt]
  unfold fiberCap
  exact mul_le_mul hm
    (mul_le_mul hf (mul_le_mul hg ht (hp T hT)
      (mul_nonneg (zero_le_one.trans (hβ 220447 (by decide)).1) (by norm_num)))
      (mul_nonneg (hp G hG) (hp T hT)) (mul_nonneg hf0 (by norm_num)))
    (mul_nonneg (hp F hF) (mul_nonneg (hp G hG) (hp T hT))) (mul_nonneg hm0 (by norm_num))

private theorem leaves_product {L : Finset ℕ}
    (hP : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 83)
    (h31 : 31 ∉ L) (h127 : 127 ∉ L) (h8191 : 8191 ∉ L) (h1327 : 1327 ∉ L) :
    ∏ q ∈ L, weight q ≤ leafCap := by
  have h := four_fiber_product (β := weight) (M0 := {3, 7, 131071, 524287})
    (F0 := {331, 21247, 84991}) (fun q hq => ⟨weight_ge_one hq, (weight_bounds q hq).2⟩)
    hP hleaf
    (fun q hq hm => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (h31 hq).elim
      · exact (h127 hq).elim
      · exact (h8191 hq).elim
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl)))
    (fun q hq hf => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf ⊢
      rcases hf with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (h1327 hq).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl))
    (fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide)
    (fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> decide)
  refine h.trans ?_
  norm_num [fiberCap, leafCap, mersenneCap, firstCap, secondCap, weight, cap, B,
    Finset.prod_insert, Finset.prod_singleton]

set_option maxHeartbeats 1000000 in
/-- The balance for the repeated prime 83 cannot have both 661 and 823 simple
at a 2-exponent of at least 22 in this residue class. -/
theorem excludes_z83_anchor {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 83 ∉ P)
    (E : (2 ^ m + 1) * (1 + 83 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 83 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h661 : 661 ∈ P) (h823 : 823 ∈ P) : False := by
  classical
  have hz : Nat.Prime 83 := by norm_num
  obtain ⟨-, -, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 83 ^ e → c ∈ ({83} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have h103 := F1 103 (by norm_num) (by decide) (by decide) 823 h823 (by decide)
  have h13 := F1 13 (by norm_num) (by decide) (by decide) 103 h103 (by decide)
  have hcut := z83_anchor_cutoff hP E hm4 h661 h823
  have habsent {q : ℕ} (hq : q ≤ 10035) (hn : q ∉ ({3, 5, 7, 13, 103, 331, 661, 823} : Finset ℕ)) :
      q ∉ P := fun hp => hn (hcut q hp hq)
  have hcz : ∀ c ∈ P, c ∉ ({83} : Finset ℕ) := by
    intro c hc h
    rw [Finset.mem_singleton.mp h] at hc
    exact hzP hc
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ B p := fun p hp =>
    weight_bounds p (hP p hp).1.two_le
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({83} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ B c → (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
    have hwp := (hBd p hp).2
    have hform := kept_parent_form (z := 83) (hP c hc).1 (hP c hc).2 hd
      (F6 c (hP c hc).1 (hP c hc).2 (hcz c hc) p hp) hodd hl
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (hP 7 hc).1 (by decide) (by decide) p hp 13 h13 hd (by decide)]
      norm_num [weight, cap, B]
    by_cases h13' : c = 13
    · subst c
      rw [F3 13 (hP 13 hc).1 (by decide) (by decide) p hp 103 h103 hd (by decide)]
      norm_num [weight, cap, B]
    by_cases h103' : c = 103
    · subst c
      rw [F3 103 (hP 103 hc).1 (by decide) (by decide) p hp 823 h823 hd (by decide)]
      norm_num [weight, cap, B]
    by_cases h331 : c = 331
    · subst c
      rw [F3 331 (hP 331 hc).1 (by decide) (by decide) p hp 661 h661 hd (by decide)]
      norm_num [weight, cap, B]
    by_cases h661' : c = 661
    · subst c
      have hcases : p = 1321 ∨ p = 219451 ∨ 338431 ≤ p := by
        rcases hform with ⟨i, j, hij⟩ | hlarge
        · have heq : p = 661 * (2 ^ i * 83 ^ j) - 1 := by omega
          rw [heq]
          exact pure661 i j (heq ▸ hpp)
        · norm_num at hlarge
          omega
      rcases hcases with rfl | rfl | hfar
      · exact (habsent (by decide) (by decide) hp).elim
      · norm_num [weight, cap, B]
      · exact far_step (c := 661) (N := 338431) (by decide) hfar hwp (by norm_num [weight, cap, B])
    by_cases h823' : c = 823
    · subst c
      exact far_step (c := 823) (N := 842751) (by decide)
        (parent_lower hpp hform (by decide) pure823) hwp (by norm_num [weight, cap, B])
    by_cases h219451 : c = 219451
    · subst c
      exact far_step (c := 219451) (N := 1755607) (by decide)
        (parent_lower hpp hform (by decide) pure219451) hwp (by norm_num [weight, cap, B])
    by_cases h21247 : c = 21247
    · subst c
      exact far_step (c := 21247) (N := 2719615) (by decide)
        (parent_lower hpp hform (by decide) pure21247) hwp (by norm_num [weight, cap, B])
    by_cases h84991 : c = 84991
    · subst c
      exact far_step (c := 84991) (N := 10878847) (by decide)
        (parent_lower hpp hform (by decide) pure84991) hwp (by norm_num [weight, cap, B])
    by_cases h131071 : c = 131071
    · subst c
      exact far_step (c := 131071) (N := 4194271) (by decide)
        (parent_lower hpp hform (by decide) pure131071) hwp (by norm_num [weight, cap, B])
    exact (hne (by simp [weight, h3, h5, h7, h13', h103', h331, h661', h823',
      h219451, h21247, h84991, h131071])).elim
  obtain ⟨L, hLP, hleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun q hq => hP q (hLP hq)
  have hZ := leaves_product hL (fun q hq c hc hc2 hd =>
    Finset.mem_singleton.mp (hleaf q hq c hc hc2 hd))
    (fun h => habsent (by decide) (by decide) (hLP h))
    (fun h => habsent (by decide) (by decide) (hLP h))
    (fun h => habsent (by decide) (by decide) (hLP h))
    (fun h => habsent (by decide) (by decide) (hLP h))
  have hL0 : 0 ≤ ∏ q ∈ L, weight q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (weight_ge_one (hL q hq).1.two_le)
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 83 ^ 32 : ℕ) : ℚ) / ((83 ^ 32 : ℕ) : ℚ)) *
      (1 * leafCap) < 2 := by
    norm_num [leafCap, mersenneCap, firstCap, secondCap, weight, cap, B]
  exact table_close hm (by simpa using hmain) (by positivity)
    (kk_le (by decide : 1 ≤ (83 : ℕ)) (le_refl 83) he) (by norm_num) hL0 hZ hnum

/-- The 83 branch has 2-exponent at most 21 if both 661 and 823 divide the number. -/
theorem h2_z83_anchor_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 83)
    (he : n.factorization 83 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (h661 : 661 ∣ n) (h823 : 823 ∣ n) : padicValNat 2 n ≤ 21 := by
  by_contra! hgt
  have hz : Nat.Prime 83 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 83 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 83 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 83).mpr rfl).2.2
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({83} : Finset ℕ))
  have hzP : 83 ∉ P :=
    fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 83)
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp83 : p ≠ 83) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2,
      Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun hm => hp83 (Finset.mem_singleton.mp hm)⟩
  exact excludes_z83_anchor hP hzP E h4 (by omega) (by omega)
    (hmem (by norm_num) (by decide) (by decide) h661)
    (hmem (by norm_num) (by decide) (by decide) h823)

end OMA.Erdos1052Z83


namespace OMA.Erdos1052Z83

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B two_pow_mul_pow_of_odd_primes_eq fiber_bound zleaf_bound
    kernel_balance_one B_anti)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 lower_kill kill_7_13_31 kill_7_13_103_127 nx7 nx13 kept_parent_form
    far_of_small far_step table_close kk_le)

/-- The least odd prime divisor in the non-pure cofactor gives a lower
bound for a kept parent. -/
private theorem kept_parent_form_above {p c z N : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1)
    (hsq : ¬ c * c ∣ p + 1) (hpodd : p % 2 = 1)
    (hr : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ≠ c → r ∣ p + 1 → N ≤ r) :
    (∃ i j : ℕ, p + 1 = c * (2 ^ i * z ^ j)) ∨ 2 * c * N ≤ p + 1 := by
  obtain ⟨M, hM⟩ := hd
  have hM0 : M ≠ 0 := by rintro rfl; omega
  by_cases hall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ M → r = z
  · obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq hM0 hall
    exact Or.inl ⟨i, j, hM.trans (congrArg (fun x => c * x) hij)⟩
  · right
    push Not at hall
    obtain ⟨r, hprime, h2, hdiv, hz⟩ := hall
    have hpdiv : r ∣ p + 1 := by
      rw [hM]
      exact Dvd.dvd.mul_left hdiv c
    have hrc : r ≠ c := by
      rintro rfl
      exact hsq (by rw [hM]; exact mul_dvd_mul_left r hdiv)
    have hMeven : 2 ∣ M := by
      have hcodd := hc.eq_two_or_odd.resolve_left hc2
      have hprod : (c * M) % 2 = 0 := by rw [← hM]; omega
      rw [Nat.mul_mod, hcodd] at hprod
      simp only [one_mul, Nat.mod_mod] at hprod
      exact Nat.dvd_of_mod_eq_zero hprod
    have h2r : 2 * r ∣ M :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes Nat.prime_two hprime).mpr h2.symm)
        hMeven hdiv
    calc
      2 * c * N ≤ 2 * c * r := Nat.mul_le_mul_left _ (hr r hprime h2 hz hrc hpdiv)
      _ = c * (2 * r) := by ring
      _ ≤ c * M := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) h2r)
      _ = p + 1 := hM.symm

private theorem twice_or_four_times {p c : ℕ} (hc : c % 2 = 1) (hp : p % 2 = 1)
    (hd : c ∣ p + 1) : p = 2 * c - 1 ∨ 4 * c - 1 ≤ p := by
  obtain ⟨k, hk⟩ := hd
  have hmod : (c * k) % 2 = 0 := by rw [← hk]; omega
  rw [Nat.mul_mod, hc, one_mul, Nat.mod_mod] at hmod
  by_cases h2 : k = 2
  · left
    subst k
    omega
  · right
    have h4 : 4 ≤ k := by
      have hpos : 0 < k := by
        by_contra! h
        have hk0 : k = 0 := by omega
        rw [hk0, Nat.mul_zero] at hk
        omega
      omega
    have := Nat.mul_le_mul_left c h4
    omega

private theorem parent61_min {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) : 487 ≤ p := by
  by_contra! h
  obtain ⟨k, hk⟩ := hd
  have hkl : k < 8 := by omega
  have he : p = 61 * k - 1 := by omega
  rw [he] at hp
  interval_cases k <;> norm_num at hp

private theorem pure2647 :
    ∀ i j : ℕ, (2647 * (2 ^ i * 83 ^ j) - 1).Prime →
      338815 ≤ 2647 * (2 ^ i * 83 ^ j) - 1 := by
  apply far_of_small (i0 := 7) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem pure10567 :
    ∀ i j : ℕ, (10567 * (2 ^ i * 83 ^ j) - 1).Prime →
      1352575 ≤ 10567 * (2 ^ i * 83 ^ j) - 1 := by
  apply far_of_small (i0 := 7) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem pure16381 :
    ∀ i j : ℕ, (16381 * (2 ^ i * 83 ^ j) - 1).Prime →
      2096767 ≤ 16381 * (2 ^ i * 83 ^ j) - 1 := by
  apply far_of_small (i0 := 7) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem pure1663 :
    ∀ i j : ℕ, (1663 * (2 ^ i * 83 ^ j) - 1).Prime →
      212863 ≤ 1663 * (2 ^ i * 83 ^ j) - 1 := by
  apply far_of_small (i0 := 7) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem pure127 :
    ∀ i j : ℕ, (127 * (2 ^ i * 83 ^ j) - 1).Prime →
      16255 ≤ 127 * (2 ^ i * 83 ^ j) - 1 := by
  apply far_of_small (i0 := 7) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem pure1327 :
    ∀ i j : ℕ, (1327 * (2 ^ i * 83 ^ j) - 1).Prime →
      42463 ≤ 1327 * (2 ^ i * 83 ^ j) - 1 := by
  apply far_of_small (i0 := 5) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i hi
  interval_cases i <;> norm_num

private theorem pure103 (i j : ℕ) (hp : (103 * (2 ^ i * 83 ^ j) - 1).Prime) :
    103 * (2 ^ i * 83 ^ j) - 1 = 823 ∨ 13183 ≤ 103 * (2 ^ i * 83 ^ j) - 1 := by
  by_cases hfar : 13183 ≤ 103 * (2 ^ i * 83 ^ j) - 1
  · exact Or.inr hfar
  have hn : 103 * (2 ^ i * 83 ^ j) - 1 < 103 * 2 ^ 7 - 1 := by omega
  obtain ⟨⟨hi, hj⟩, h⟩ := exponent_bounds (c := 103) (k := 7) (by decide) hn
  interval_cases j
  · interval_cases i <;> first | decide | norm_num at hp
  · have hi0 : i = 0 := by
      by_contra! hi0
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ i by omega)
      norm_num at h this
      omega
    subst i
    norm_num at hp

private theorem pure331 (i j : ℕ) (hp : (331 * (2 ^ i * 83 ^ j) - 1).Prime) :
    331 * (2 ^ i * 83 ^ j) - 1 = 661 ∨ 331 * (2 ^ i * 83 ^ j) - 1 = 2647 ∨
      5295 ≤ 331 * (2 ^ i * 83 ^ j) - 1 := by
  by_cases hfar : 5295 ≤ 331 * (2 ^ i * 83 ^ j) - 1
  · exact Or.inr (Or.inr hfar)
  have hn : 331 * (2 ^ i * 83 ^ j) - 1 < 331 * 2 ^ 4 - 1 := by omega
  obtain ⟨⟨hi, hj⟩, h⟩ := exponent_bounds (c := 331) (k := 4) (by decide) hn
  interval_cases j
  · interval_cases i <;> first | decide | norm_num at hp
  · have := Nat.one_le_pow i 2 (by decide)
    norm_num at h
    omega

private theorem pure1321 (i j : ℕ) (hp : (1321 * (2 ^ i * 83 ^ j) - 1).Prime) :
    1321 * (2 ^ i * 83 ^ j) - 1 = 10567 ∨ 21135 ≤ 1321 * (2 ^ i * 83 ^ j) - 1 := by
  by_cases hfar : 21135 ≤ 1321 * (2 ^ i * 83 ^ j) - 1
  · exact Or.inr hfar
  have hn : 1321 * (2 ^ i * 83 ^ j) - 1 < 1321 * 2 ^ 4 - 1 := by omega
  obtain ⟨⟨hi, hj⟩, h⟩ := exponent_bounds (c := 1321) (k := 4) (by decide) hn
  interval_cases j
  · interval_cases i <;> first | decide | norm_num at hp
  · have := Nat.one_le_pow i 2 (by decide)
    norm_num at h
    omega

private theorem pure13 (i j : ℕ) (hp : (13 * (2 ^ i * 83 ^ j) - 1).Prime) :
    13 * (2 ^ i * 83 ^ j) - 1 = 103 ∨ 13 * (2 ^ i * 83 ^ j) - 1 = 1663 ∨
      3301 ≤ 13 * (2 ^ i * 83 ^ j) - 1 := by
  by_cases hfar : 3301 ≤ 13 * (2 ^ i * 83 ^ j) - 1
  · exact Or.inr (Or.inr hfar)
  have hn : 13 * (2 ^ i * 83 ^ j) - 1 < 13 * 2 ^ 8 - 1 := by omega
  obtain ⟨⟨hi, hj⟩, h⟩ := exponent_bounds (c := 13) (k := 8) (by decide) hn
  interval_cases j
  · interval_cases i <;> first | decide | norm_num at hp
  · have hi' : i < 2 := by
      by_contra! hi'
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hi'
      norm_num at h this
      omega
    interval_cases i <;> norm_num at hp


private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

private def b103 (P : Finset ℕ) : ℚ :=
  if 823 ∈ P then A 103 * cap 823 842751 else cap 103 13183

private def b13 (P : Finset ℕ) : ℚ :=
  if 103 ∈ P then A 13 * b103 P
  else if 127 ∈ P then A 13 * cap 1663 212863 else cap 13 883

private def b7 (P : Finset ℕ) : ℚ :=
  if 13 ∈ P then A 7 * b13 P else cap 7 181

private def b1321 : ℚ := A 1321 * cap 10567 1352575

private def b661 (P : Finset ℕ) : ℚ :=
  if 1321 ∈ P then A 661 * b1321 else cap 661 338431

private def b331 (P : Finset ℕ) : ℚ :=
  if 661 ∈ P then A 331 * b661 P else A 331 * cap 2647 338815

private def selectedWeight (P : Finset ℕ) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
  if p = 7 then b7 P else if p = 13 then b13 P else
  if p = 31 then (if 31 ∈ P then A 31 * cap 61 487 else 1) else
  if p = 61 then cap 61 487 else if p = 103 then b103 P else
  if p = 127 then (if 127 ∈ P then cap 127 16255 else 1) else
  if p = 331 then b331 P else if p = 661 then b661 P else
  if p = 823 then cap 823 842751 else if p = 1321 then b1321 else
  if p = 1327 then (if 1327 ∈ P then cap 1327 42463 else 1) else
  if p = 1663 then cap 1663 212863 else if p = 2647 then cap 2647 338815 else
  if p = 8191 then A 8191 * cap 16381 2096767 else
  if p = 10567 then cap 10567 1352575 else if p = 16381 then cap 16381 2096767 else
  if p = 21247 then cap 21247 2719615 else if p = 84991 then cap 84991 10878847 else
  if p = 131071 then cap 131071 4194271 else if p = 219451 then cap 219451 1755607 else B p

private theorem A_ge_one (p : ℕ) : 1 ≤ A p := by
  unfold A
  exact le_add_of_nonneg_right (by positivity)

private theorem selected_bounds (P : Finset ℕ) (p : ℕ) (hp : 2 ≤ p) :
    (p ∈ P → A p ≤ selectedWeight P p) ∧ 1 ≤ selectedWeight P p ∧
      selectedWeight P p ≤ B p := by
  by_cases h3 : p = 3
  · subst p
    norm_num [selectedWeight, A, B, cap]
  by_cases h5 : p = 5
  · subst p
    norm_num [selectedWeight, A, B, cap]
  by_cases h7 : p = 7
  · subst p
    by_cases hP13 : 13 ∈ P <;> by_cases hP103 : 103 ∈ P <;> by_cases hP127 : 127 ∈ P <;> by_cases hP823 : 823 ∈ P <;>
      norm_num [selectedWeight, A, B, cap, b7, b13, b103, hP13, hP103, hP127, hP823]
  by_cases h13 : p = 13
  · subst p
    by_cases hP103 : 103 ∈ P <;> by_cases hP127 : 127 ∈ P <;> by_cases hP823 : 823 ∈ P <;>
      norm_num [selectedWeight, A, B, cap, b13, b103, hP103, hP127, hP823]
  by_cases h31 : p = 31
  · subst p
    by_cases hP31 : 31 ∈ P <;>
      norm_num [selectedWeight, A, B, cap, hP31]
  by_cases h61 : p = 61
  · subst p
    norm_num [selectedWeight, A, B, cap]
  by_cases h103 : p = 103
  · subst p
    by_cases hP823 : 823 ∈ P <;>
      norm_num [selectedWeight, A, B, cap, b103, hP823]
  by_cases h127 : p = 127
  · subst p
    by_cases hP127 : 127 ∈ P <;>
      norm_num [selectedWeight, A, B, cap, hP127]
  by_cases h331 : p = 331
  · subst p
    by_cases hP661 : 661 ∈ P <;> by_cases hP1321 : 1321 ∈ P <;>
      norm_num [selectedWeight, A, B, cap, b331, b661, b1321, hP661, hP1321]
  by_cases h661 : p = 661
  · subst p
    by_cases hP1321 : 1321 ∈ P <;>
      norm_num [selectedWeight, A, B, cap, b661, b1321, hP1321]
  by_cases h823 : p = 823
  · subst p
    norm_num [selectedWeight, A, B, cap]
  by_cases h1321 : p = 1321
  · subst p
    norm_num [selectedWeight, A, B, cap, b1321]
  by_cases h1327 : p = 1327
  · subst p
    by_cases hP1327 : 1327 ∈ P <;>
      norm_num [selectedWeight, A, B, cap, hP1327]
  by_cases h1663 : p = 1663
  · subst p
    norm_num [selectedWeight, A, B, cap]
  by_cases h2647 : p = 2647
  · subst p
    norm_num [selectedWeight, A, B, cap]
  by_cases h8191 : p = 8191
  · subst p
    norm_num [selectedWeight, A, B, cap]
  by_cases h10567 : p = 10567
  · subst p
    norm_num [selectedWeight, A, B, cap]
  by_cases h16381 : p = 16381
  · subst p
    norm_num [selectedWeight, A, B, cap]
  by_cases h21247 : p = 21247
  · subst p
    norm_num [selectedWeight, A, B, cap]
  by_cases h84991 : p = 84991
  · subst p
    norm_num [selectedWeight, A, B, cap]
  by_cases h131071 : p = 131071
  · subst p
    norm_num [selectedWeight, A, B, cap]
  by_cases h219451 : p = 219451
  · subst p
    norm_num [selectedWeight, A, B, cap]
  simp only [selectedWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31, if_neg h61,
    if_neg h103, if_neg h127, if_neg h331, if_neg h661, if_neg h823, if_neg h1321,
    if_neg h1327, if_neg h1663, if_neg h2647, if_neg h8191, if_neg h10567, if_neg h16381,
    if_neg h21247, if_neg h84991, if_neg h131071, if_neg h219451]
  exact ⟨fun _ => one_add_le_B hp, (A_ge_one p).trans (one_add_le_B hp), le_rfl⟩

private def allMersenne : Finset ℕ := {3, 7, 31, 127, 8191, 131071, 524287}
private def allFirst : Finset ℕ := {331, 1327, 21247, 84991}

private theorem selected_leaves {L P : Finset ℕ}
    (hP : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 83) :
    ∏ q ∈ L, selectedWeight P q ≤ fiberCap (selectedWeight P) allMersenne allFirst := by
  apply four_fiber_product (fun p hp => (selected_bounds P p hp).2) hP hleaf
  · exact fun _ _ h => h
  · exact fun _ _ h => h
  · intro q hq
    simp only [allMersenne, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro q hq
    simp only [allFirst, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide


private theorem parent_exhausts {p c M : ℕ} {R : ℕ → Prop} (hp : p.Prime)
    (hform : (∃ i j : ℕ, p + 1 = c * (2 ^ i * 83 ^ j)) ∨ M ≤ p + 1)
    (hpure : ∀ i j : ℕ, (c * (2 ^ i * 83 ^ j) - 1).Prime → R (c * (2 ^ i * 83 ^ j) - 1))
    (hlarge : M ≤ p + 1 → R p) : R p := by
  rcases hform with ⟨i, j, he⟩ | hlarge'
  · have heq : p = c * (2 ^ i * 83 ^ j) - 1 := by omega
    rw [heq]
    exact hpure i j (heq ▸ hp)
  · exact hlarge hlarge'

set_option maxHeartbeats 3000000 in
private theorem selected_weight_step {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 83 ∉ P)
    (E : (2 ^ m + 1) * (1 + 83 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 83 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) :
    ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({83} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      selectedWeight P c ≠ B c → A c * selectedWeight P p ≤ selectedWeight P c := by
  classical
  have hz : Nat.Prime 83 := by norm_num
  obtain ⟨hp3, hp5, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 83 ^ e → c ∈ ({83} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  intro p hp c hc hd hl hne
  have hpp := (hP p hp).1
  have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
  have hwp := (selected_bounds P p hpp.two_le).2.2
  have hcz : c ∉ ({83} : Finset ℕ) := fun h => hzP (Finset.mem_singleton.mp h ▸ hc)
  have hsq := F6 c (hP c hc).1 (hP c hc).2 hcz p hp
  have hform := kept_parent_form (z := 83) (hP c hc).1 (hP c hc).2 hd hsq hodd hl
  by_cases h3 : c = 3
  · subst c
    rw [h3src p hp hd]
    norm_num [A, selectedWeight]
  by_cases h5 : c = 5
  · subst c
    exact (h5no p hp hd).elim
  by_cases h7 : c = 7
  · subst c
    by_cases h13 : 13 ∈ P
    · rw [F3 7 (hP 7 hc).1 (by decide) (by decide) p hp 13 h13 hd (by decide)]
      simp [selectedWeight, b7, h13]
    · rcases nx7 (z := 83) (by decide) hpp hd hsq hl with rfl | hfar
      · exact (h13 hp).elim
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp
          (by norm_num [selectedWeight, b7, h13, cap, B])
  by_cases h13 : c = 13
  · subst c
    by_cases h103 : 103 ∈ P
    · rw [F3 13 (hP 13 hc).1 (by decide) (by decide) p hp 103 h103 hd (by decide)]
      simp [selectedWeight, b13, h103]
    · by_cases h127 : 127 ∈ P
      · have hp7 := F1 7 (by norm_num) (by decide) (by decide) 13 hc (by decide)
        have hsv : ({3, 5, 7, 13, 127} : Finset ℕ) ⊆ P := by
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> assumption
        have hcut := lower_prod_cutoff (cutoff := 126) hP hz E hsv (by
          norm_num [Finset.prod_insert, Finset.prod_singleton])
        have hbetter := kept_parent_form_above (z := 83) (N := 127) (hP 13 hc).1
          (by decide) hd hsq hodd (fun r hr hr2 hrz hrc hrd => by
            by_contra! hlt
            have hrz' : r ∉ ({83} : Finset ℕ) := by simpa using hrz
            have hrP := F1 r hr hr2 hrz' p hp hrd
            have hrl := hl r hr hr2 hrz' hrd
            by_cases hs : r ∈ ({3, 5, 7, 13, 127} : Finset ℕ)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              rcases hs with rfl | rfl | rfl | rfl | rfl <;> omega
            · have := hcut r hrP hs
              omega)
        have hcases : p = 103 ∨ p = 1663 ∨ 3301 ≤ p :=
          parent_exhausts (R := fun q => q = 103 ∨ q = 1663 ∨ 3301 ≤ q) hpp hbetter pure13 (fun h => Or.inr (Or.inr (Nat.le_of_succ_le_succ h)))
        rcases hcases with rfl | rfl | hfar
        · exact (h103 hp).elim
        · simp [selectedWeight, b13, h103, h127]
        · exact far_step (c := 13) (N := 3301) (by decide) hfar hwp
            (by norm_num [selectedWeight, b13, h103, h127, A, B, cap])
      · rcases nx13 (z := 83) (by decide) hpp hd hsq hl with rfl | hfar
        · exact (h103 hp).elim
        · exact far_step (c := 13) (N := 883) (by decide) hfar hwp
            (by norm_num [selectedWeight, b13, h103, h127, cap, B])
  by_cases h31 : c = 31
  · subst c
    rcases twice_or_four_times (c := 31) (by decide) hodd hd with h61 | hfar
    · rw [show p = 61 from h61]
      simp [selectedWeight, hc]
    · exact far_step (c := 31) (N := 123) (by decide) hfar hwp
        (by norm_num [selectedWeight, A, B, cap, hc])
  by_cases h61 : c = 61
  · subst c
    exact far_step (c := 61) (N := 487) (by decide) (parent61_min hpp hd) hwp
      (by norm_num [selectedWeight, cap, B])
  by_cases h103 : c = 103
  · subst c
    by_cases h823 : 823 ∈ P
    · rw [F3 103 (hP 103 hc).1 (by decide) (by decide) p hp 823 h823 hd (by decide)]
      simp [selectedWeight, b103, h823]
    · have hcases : p = 823 ∨ 13183 ≤ p :=
        parent_exhausts (R := fun q => q = 823 ∨ 13183 ≤ q) hpp hform pure103 (fun h =>
          Or.inr (Nat.le_of_succ_le_succ (le_trans (by decide : 13184 ≤ 2 * 103 * (103 + 1)) h)))
      rcases hcases with rfl | hfar
      · exact (h823 hp).elim
      · exact far_step (c := 103) (N := 13183) (by decide) hfar hwp
          (by norm_num [selectedWeight, b103, h823, cap, B])
  by_cases h331 : c = 331
  · subst c
    by_cases h661 : 661 ∈ P
    · rw [F3 331 (hP 331 hc).1 (by decide) (by decide) p hp 661 h661 hd (by decide)]
      simp [selectedWeight, b331, h661]
    · have hcases : p = 661 ∨ p = 2647 ∨ 5295 ≤ p :=
        parent_exhausts (R := fun q => q = 661 ∨ q = 2647 ∨ 5295 ≤ q) hpp hform pure331 (fun h =>
          Or.inr (Or.inr (Nat.le_of_succ_le_succ (le_trans (by decide : 5296 ≤ 2 * 331 * (331 + 1)) h))))
      rcases hcases with rfl | rfl | hfar
      · exact (h661 hp).elim
      · simp [selectedWeight, b331, h661]
      · exact far_step (c := 331) (N := 5295) (by decide) hfar hwp
          (by norm_num [selectedWeight, b331, h661, A, B, cap])
  by_cases h661 : c = 661
  · subst c
    by_cases h1321 : 1321 ∈ P
    · rw [F3 661 (hP 661 hc).1 (by decide) (by decide) p hp 1321 h1321 hd (by decide)]
      simp [selectedWeight, b661, h1321]
    · have hcases : p = 1321 ∨ p = 219451 ∨ 338431 ≤ p :=
        parent_exhausts (R := fun q => q = 1321 ∨ q = 219451 ∨ 338431 ≤ q) hpp hform pure661 (fun h =>
          Or.inr (Or.inr (Nat.le_of_succ_le_succ (le_trans (by decide : 338432 ≤ 2 * 661 * (661 + 1)) h))))
      rcases hcases with rfl | rfl | hfar
      · exact (h1321 hp).elim
      · norm_num [selectedWeight, b661, h1321, A, B, cap]
      · exact far_step (c := 661) (N := 338431) (by decide) hfar hwp
          (by norm_num [selectedWeight, b661, h1321, cap, B])
  by_cases h1321 : c = 1321
  · subst c
    have hcases : p = 10567 ∨ 21135 ≤ p := parent_exhausts (R := fun q => q = 10567 ∨ 21135 ≤ q) hpp hform pure1321 (fun h =>
          Or.inr (Nat.le_of_succ_le_succ (le_trans (by decide : 21136 ≤ 2 * 1321 * (1321 + 1)) h)))
    rcases hcases with rfl | hfar
    · simp [selectedWeight, b1321]
    · exact far_step (c := 1321) (N := 21135) (by decide) hfar hwp
        (by norm_num [selectedWeight, b1321, A, B, cap])
  by_cases h8191 : c = 8191
  · subst c
    rcases twice_or_four_times (c := 8191) (by decide) hodd hd with he | hfar
    · rw [show p = 16381 from he]
      simp [selectedWeight]
    · exact far_step (c := 8191) (N := 32763) (by decide) hfar hwp
        (by norm_num [selectedWeight, A, B, cap])
  by_cases h127 : c = 127
  · subst c
    exact far_step (c := 127) (N := 16255) (by decide)
      (parent_lower hpp hform (by decide) pure127) hwp (by norm_num [selectedWeight, cap, B, hc])
  by_cases h823 : c = 823
  · subst c
    exact far_step (c := 823) (N := 842751) (by decide)
      (parent_lower hpp hform (by decide) pure823) hwp (by norm_num [selectedWeight, cap, B])
  by_cases h1327 : c = 1327
  · subst c
    exact far_step (c := 1327) (N := 42463) (by decide)
      (parent_lower hpp hform (by decide) pure1327) hwp (by norm_num [selectedWeight, cap, B, hc])
  by_cases h1663 : c = 1663
  · subst c
    exact far_step (c := 1663) (N := 212863) (by decide)
      (parent_lower hpp hform (by decide) pure1663) hwp (by norm_num [selectedWeight, cap, B])
  by_cases h2647 : c = 2647
  · subst c
    exact far_step (c := 2647) (N := 338815) (by decide)
      (parent_lower hpp hform (by decide) pure2647) hwp (by norm_num [selectedWeight, cap, B])
  by_cases h10567 : c = 10567
  · subst c
    exact far_step (c := 10567) (N := 1352575) (by decide)
      (parent_lower hpp hform (by decide) pure10567) hwp (by norm_num [selectedWeight, cap, B])
  by_cases h16381 : c = 16381
  · subst c
    exact far_step (c := 16381) (N := 2096767) (by decide)
      (parent_lower hpp hform (by decide) pure16381) hwp (by norm_num [selectedWeight, cap, B])
  by_cases h21247 : c = 21247
  · subst c
    exact far_step (c := 21247) (N := 2719615) (by decide)
      (parent_lower hpp hform (by decide) pure21247) hwp (by norm_num [selectedWeight, cap, B])
  by_cases h84991 : c = 84991
  · subst c
    exact far_step (c := 84991) (N := 10878847) (by decide)
      (parent_lower hpp hform (by decide) pure84991) hwp (by norm_num [selectedWeight, cap, B])
  by_cases h131071 : c = 131071
  · subst c
    exact far_step (c := 131071) (N := 4194271) (by decide)
      (parent_lower hpp hform (by decide) pure131071) hwp (by norm_num [selectedWeight, cap, B])
  by_cases h219451 : c = 219451
  · subst c
    exact far_step (c := 219451) (N := 1755607) (by decide)
      (parent_lower hpp hform (by decide) pure219451) hwp (by norm_num [selectedWeight, cap, B])
  exact (hne (by simp only [selectedWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13,
    if_neg h31, if_neg h61, if_neg h103, if_neg h127, if_neg h331, if_neg h661, if_neg h823,
    if_neg h1321, if_neg h1327, if_neg h1663, if_neg h2647, if_neg h8191, if_neg h10567,
    if_neg h16381, if_neg h21247, if_neg h84991, if_neg h131071, if_neg h219451])).elim


private theorem selected_fiberCap (β : ℕ → ℚ) :
    fiberCap β allMersenne allFirst =
      (β 3 * (β 7 * (β 31 * (β 127 * (β 8191 * (β 131071 * β 524287))))) *
        (1073741824 / 1073741822)) *
      ((β 331 * (β 1327 * (β 21247 * β 84991)) * (679936 / 679934)) *
        ((β 220447 * (3527168 / 3527166)) * (571787 / 571784))) := by
  simp [fiberCap, allMersenne, allFirst, Finset.prod_insert, Finset.prod_singleton]


set_option maxHeartbeats 4000000 in
private theorem z83_products {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 83 ∉ P)
    (E : (2 ^ m + 1) * (1 + 83 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 83 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) :
    (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 83 ^ 32 : ℕ) : ℚ) / ((83 ^ 32 : ℕ) : ℚ)) *
      (1 * fiberCap (selectedWeight P) allMersenne allFirst) < 2 := by
  have hz : Nat.Prime 83 := by norm_num
  obtain ⟨h3P, h5P, -, -⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 83 ^ e → c ∈ ({83} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  rw [selected_fiberCap]
  by_cases h13 : 13 ∈ P
  · have h7 : 7 ∈ P := F1 7 (by norm_num) (by decide) (by decide) 13 h13 (by decide)
    have h31 : 31 ∉ P := fun h => kill_7_13_31 hP hz E h3P h5P h7 h13 h
    by_cases h103 : 103 ∈ P
    · have h127 : 127 ∉ P :=
        fun h => kill_7_13_103_127 hP hz E h3P h5P h7 h13 h103 h
      by_cases h661 : 661 ∈ P
      · by_cases h823 : 823 ∈ P
        · exact (excludes_z83_anchor hP hzP E hm4 hm he h661 h823).elim
        · by_cases h1321 : 1321 ∈ P
          · have h331 := F1 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
            have h1327 : 1327 ∉ P := by
              intro hp
              refine lower_kill hP hz E (S := {3, 5, 7, 13, 103, 331, 661, 1321, 1327}) ?_ ?_
              · intro q hq
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
              · norm_num [Finset.prod_insert, Finset.prod_singleton]
            norm_num [selectedWeight, A, B, cap, b7, b13, b103, b331, b661, b1321,
              h13, h103, h31, h127, h661, h823, h1321, h1327]
          · by_cases h1327 : 1327 ∈ P <;>
              norm_num [selectedWeight, A, B, cap, b7, b13, b103, b331, b661,
                h13, h103, h31, h127, h661, h823, h1321, h1327]
      · by_cases h823 : 823 ∈ P <;> by_cases h1327 : 1327 ∈ P <;>
          norm_num [selectedWeight, A, B, cap, b7, b13, b103, b331,
            h13, h103, h31, h127, h661, h823, h1327]
    · by_cases h127 : 127 ∈ P <;> by_cases h661 : 661 ∈ P <;>
        by_cases h1321 : 1321 ∈ P <;> by_cases h1327 : 1327 ∈ P <;>
        norm_num [selectedWeight, A, B, cap, b7, b13, b331, b661, b1321,
          h13, h103, h31, h127, h661, h1321, h1327]
  · by_cases h31 : 31 ∈ P <;> by_cases h127 : 127 ∈ P <;> by_cases h661 : 661 ∈ P <;>
      by_cases h1321 : 1321 ∈ P <;> by_cases h1327 : 1327 ∈ P <;>
      norm_num [selectedWeight, A, B, cap, b7, b331, b661, b1321, h13, h31, h127, h661, h1321, h1327]

/-- At large 2-exponent, the balance for the repeated prime 83 in H2 is impossible. -/
theorem excludes_large_balance_z83 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 83 ∉ P)
    (E : (2 ^ m + 1) * (1 + 83 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 83 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) : False := by
  have hz : Nat.Prime 83 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 83 ^ e → c ∈ ({83} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ selectedWeight P p ∧ selectedWeight P p ≤ B p :=
    fun p hp => ⟨(selected_bounds P p (hP p hp).1.two_le).1 hp, (selected_bounds P p (hP p hp).1.two_le).2.2⟩
  obtain ⟨L, hLP, hleaf, hmain⟩ :=
    master_gen hP hK (by positivity) E (selectedWeight P) hB (selected_weight_step hP hzP E hm4)
  have hL := fun q hq => hP q (hLP hq)
  have hZ := selected_leaves (P := P) hL (fun q hq c hc hc2 hd =>
    Finset.mem_singleton.mp (hleaf q hq c hc hc2 hd))
  have hL0 : 0 ≤ ∏ q ∈ L, selectedWeight P q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (selected_bounds P q (hL q hq).1.two_le).2.1
  exact table_close hm (by simpa using hmain) (by positivity)
    (kk_le (by decide : 1 ≤ (83 : ℕ)) (le_refl 83) he) (by norm_num) hL0 hZ
    (z83_products hP hzP E hm4 hm he)

/-- The full 83 branch of H2 has 2-exponent at most 21. -/
theorem h2_z83_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 83)
    (he : n.factorization 83 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra! hgt
  have hz : Nat.Prime 83 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 83 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 83 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 83).mpr rfl).2.2
  have hzP : 83 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({83} : Finset ℕ)) :=
    fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 83)
  exact excludes_large_balance_z83 hP hzP E h4 (by omega) (by omega)

end OMA.Erdos1052Z83

namespace OMA.Erdos1052H2Bounds

def remainingSmallPrimes : Finset ℕ := {23, 41, 53, 79, 83, 97}

theorem bounded_on_37 : BoundedOn ({37} : Finset ℕ) := by
  refine ⟨21, ?_⟩
  intro n hn z _ hz hS he _ _ h4
  have hz' : z = 37 := Finset.mem_singleton.mp hz
  subst z
  exact OMA.Erdos1052Z37.h2_z37_bound hn hS he h4

/-- Nine repeated-prime choices in H2 now have bounds of 21. Bounds for
23, 41, 53, 79, 83, 97 and 199 suffice to complete H2. -/
theorem h2_from_seven_remaining_primes :
    BoundedOn remainingSmallPrimes → BoundedOn largerEightPrimes →
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro hs hl
  exact h2_from_eight_cases
    (bound_on_cover (target := smallerNinePrimes) hs bounded_on_37 (by decide)) hl

end OMA.Erdos1052H2Bounds

namespace OMA.Erdos1052Z79

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 kill_7_13_103_127 nx7 nx13 nx31 nx61 nx103 far_step
    kept_parent_form lower_kill table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)

private def b61 : ℚ := (62 / 61) * (488 / 486)
private def b31 : ℚ := (32 / 31) * b61
private def b823 : ℚ := (824 / 823) * (130034 / 130032)
private def b103 : ℚ := (104 / 103) * b823
private def b127 : ℚ := (128 / 127) * (32512 / 32510)
private def b1663 : ℚ := (1664 / 1663) * (262754 / 262752)
private def b2053 : ℚ := (2054 / 2053) * (262784 / 262782)
private def b313 : ℚ := (314 / 313) * (2504 / 2502)
private def b5023 : ℚ := (5024 / 5023) * (793634 / 793632)
private def b631 : ℚ := (632 / 631) * (99698 / 99696)
private def b10111 : ℚ := (10112 / 10111) * (1597538 / 1597536)

private noncomputable def b13 (P : Finset ℕ) : ℚ := by
  classical
  exact if 103 ∈ P then (14 / 13) * b103 else
    if 127 ∈ P then (14 / 13) * b1663 else (14 / 13) * (884 / 882)

private noncomputable def b7 (P : Finset ℕ) : ℚ := by
  classical
  exact if 13 ∈ P then (8 / 7) * b13 P else (8 / 7) * (182 / 180)

private noncomputable def b157 (P : Finset ℕ) : ℚ := by
  classical
  exact if 313 ∈ P then (158 / 157) * b313 else (158 / 157) * b5023

private noncomputable def weight (P : Finset ℕ) (p : ℕ) : ℚ := by
  classical
  exact if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 P else
    if p = 13 then b13 P else if p = 31 then (if 31 ∈ P then b31 else 1) else
    if p = 61 then b61 else if p = 103 then b103 else
    if p = 127 then (if 127 ∈ P then b127 else 1) else
    if p = 157 then (if 157 ∈ P then b157 P else 1) else
    if p = 313 then b313 else if p = 631 then (if 631 ∈ P then b631 else 1) else
    if p = 823 then b823 else if p = 1663 then b1663 else if p = 2053 then b2053 else
    if p = 5023 then b5023 else if p = 10111 then b10111 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def tail : ℚ :=
  (79 ^ 3 / (79 ^ 3 - 3)) * ((6390784 / 6390782) * (1294336 / 1294334))

private noncomputable def leafBound (P : Finset ℕ) : ℚ :=
  (weight P 157 * (weight P 631 * (b10111 * (49928 / 49926)))) * tail

private theorem weight_bounds {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight P p ∧
      weight P p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  classical
  intro p hp
  by_cases h3 : p = 3
  · subst p
    norm_num [weight]
  by_cases h5 : p = 5
  · subst p
    norm_num [weight]
  by_cases h7 : p = 7
  · subst p
    by_cases hin13 : 13 ∈ P <;> by_cases hin103 : 103 ∈ P <;> by_cases hin127 : 127 ∈ P <;>
      norm_num [weight, b7, b13, b103, b823, b1663, hin13, hin103, hin127]
  by_cases h13 : p = 13
  · subst p
    by_cases hin103 : 103 ∈ P <;> by_cases hin127 : 127 ∈ P <;>
      norm_num [weight, b13, b103, b823, b1663, hin103, hin127]
  by_cases h31 : p = 31
  · subst p
    norm_num [weight, b31, b61, hp]
  by_cases h61 : p = 61
  · subst p
    norm_num [weight, b61]
  by_cases h103 : p = 103
  · subst p
    norm_num [weight, b103, b823]
  by_cases h127 : p = 127
  · subst p
    norm_num [weight, b127, hp]
  by_cases h157 : p = 157
  · subst p
    by_cases hin313 : 313 ∈ P <;>
      norm_num [weight, b157, b313, b5023, hp, hin313]
  by_cases h313 : p = 313
  · subst p
    norm_num [weight, b313]
  by_cases h631 : p = 631
  · subst p
    norm_num [weight, b631, hp]
  by_cases h823 : p = 823
  · subst p
    norm_num [weight, b823]
  by_cases h1663 : p = 1663
  · subst p
    norm_num [weight, b1663]
  by_cases h2053 : p = 2053
  · subst p
    norm_num [weight, b2053]
  by_cases h5023 : p = 5023
  · subst p
    norm_num [weight, b5023]
  by_cases h10111 : p = 10111
  · subst p
    norm_num [weight, b10111]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31, if_neg h61, if_neg h103,
    if_neg h127, if_neg h157, if_neg h313, if_neg h631, if_neg h823, if_neg h1663, if_neg h2053, if_neg h5023, if_neg h10111]
  exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩

private theorem parent103 {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 103 ∣ p + 1)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({79} : Finset ℕ) →
      c ∣ p + 1 → 103 ≤ c) : p = 823 ∨ 1647 ≤ p := by
  have hsmall := nx103 (z := 79) (by decide) hp hd hl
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
    (hl : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({79} : Finset ℕ) → t ∣ p + 1 → c ≤ t)
    (hN : N + 1 ≤ 2 * c * (c + 1))
    (hforms : ∀ i j : ℕ, (c * (2 ^ i * 79 ^ j) - 1).Prime →
      c * (2 ^ i * 79 ^ j) - 1 ∈ near ∨ N ≤ c * (2 ^ i * 79 ^ j) - 1) :
    p ∈ near ∨ N ≤ p := by
  rcases kept_parent_form (z := 79) hc hc2 hd hsq hodd hl with ⟨i, j, hij⟩ | hbig
  · have he : p = c * (2 ^ i * 79 ^ j) - 1 := by omega
    rw [he]
    exact hforms i j (he ▸ hp)
  · exact Or.inr (by omega)

private theorem prime_forms {c N i0 : ℕ} {near : Finset ℕ}
    (hc : 3 ≤ c) (hcodd : c % 2 = 1) (hN0 : N + 1 ≤ c * 2 ^ i0)
    (hN1 : N + 1 ≤ c * 316)
    (hs : ∀ i : ℕ, i < i0 → (c * 2 ^ i - 1).Prime → c * 2 ^ i - 1 ∈ near)
    (hfixed : (c * 158 - 1).Prime → c * 158 - 1 ∈ near ∨ N ≤ c * 158 - 1) :
    ∀ i j : ℕ, (c * (2 ^ i * 79 ^ j) - 1).Prime →
      c * (2 ^ i * 79 ^ j) - 1 ∈ near ∨ N ≤ c * (2 ^ i * 79 ^ j) - 1 := by
  intro i j hp
  by_cases hj : j = 0
  · subst j
    rw [pow_zero, mul_one] at hp ⊢
    by_cases hi : i < i0
    · exact Or.inl (hs i hi hp)
    · right
      have hpow : 2 ^ i0 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h := hN0.trans (Nat.mul_le_mul_left c hpow)
      omega
  · have hzj : 79 ≤ (79 : ℕ) ^ j := Nat.le_self_pow hj 79
    by_cases hi : i = 0
    · subst i
      rw [pow_zero, one_mul] at hp ⊢
      exfalso
      have hodd : (c * 79 ^ j) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod, hcodd]
        norm_num
      have hbig : 3 * 3 ≤ c * 79 ^ j := Nat.mul_le_mul hc (le_trans (by decide) hzj)
      rcases hp.eq_two_or_odd with h2 | h2 <;> omega
    · by_cases hi1 : i = 1
      · by_cases hj1 : j = 1
        · subst i; subst j
          exact hfixed hp
        · right
          have hz2 : (79 : ℕ) ^ 2 ≤ 79 ^ j := by
            exact Nat.pow_le_pow_right (by decide) (by omega)
          have hbig : 316 ≤ 2 ^ i * 79 ^ j := by
            rw [hi1, pow_one]
            exact (by decide : 316 ≤ 2 * 79 ^ 2).trans (Nat.mul_le_mul_left 2 hz2)
          have h := hN1.trans (Nat.mul_le_mul_left c hbig)
          omega
      · right
        have h4 : 4 ≤ (2 : ℕ) ^ i :=
          (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
        have hbig : 316 ≤ 2 ^ i * 79 ^ j := Nat.mul_le_mul h4 hzj
        have h := hN1.trans (Nat.mul_le_mul_left c hbig)
        omega

private theorem forms13 :
    ∀ i j : ℕ, (13 * (2 ^ i * 79 ^ j) - 1).Prime →
      13 * (2 ^ i * 79 ^ j) - 1 ∈ ({103, 1663, 2053} : Finset ℕ) ∨
      3301 ≤ 13 * (2 ^ i * 79 ^ j) - 1 := by
  apply prime_forms (i0 := 8) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | (norm_num at hp)
  · exact fun _ => Or.inl (by decide)

private theorem forms127 :
    ∀ i j : ℕ, (127 * (2 ^ i * 79 ^ j) - 1).Prime →
      127 * (2 ^ i * 79 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      32511 ≤ 127 * (2 ^ i * 79 ^ j) - 1 := by
  apply prime_forms (i0 := 9) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | (norm_num at hp)
  · intro h; norm_num at h

private theorem forms157 :
    ∀ i j : ℕ, (157 * (2 ^ i * 79 ^ j) - 1).Prime →
      157 * (2 ^ i * 79 ^ j) - 1 ∈ ({313, 5023} : Finset ℕ) ∨
      24805 ≤ 157 * (2 ^ i * 79 ^ j) - 1 := by
  apply prime_forms (i0 := 8) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | (norm_num at hp)
  · exact fun _ => Or.inr (by decide)

private theorem forms313 :
    ∀ i j : ℕ, (313 * (2 ^ i * 79 ^ j) - 1).Prime →
      313 * (2 ^ i * 79 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      2503 ≤ 313 * (2 ^ i * 79 ^ j) - 1 := by
  apply prime_forms (i0 := 3) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | (norm_num at hp)
  · exact fun _ => Or.inr (by decide)

private theorem forms631 :
    ∀ i j : ℕ, (631 * (2 ^ i * 79 ^ j) - 1).Prime →
      631 * (2 ^ i * 79 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      99697 ≤ 631 * (2 ^ i * 79 ^ j) - 1 := by
  apply prime_forms (i0 := 8) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | (norm_num at hp)
  · exact fun _ => Or.inr (by decide)

private theorem forms823 :
    ∀ i j : ℕ, (823 * (2 ^ i * 79 ^ j) - 1).Prime →
      823 * (2 ^ i * 79 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      130033 ≤ 823 * (2 ^ i * 79 ^ j) - 1 := by
  apply prime_forms (i0 := 8) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | (norm_num at hp)
  · exact fun _ => Or.inr (by decide)

private theorem forms1663 :
    ∀ i j : ℕ, (1663 * (2 ^ i * 79 ^ j) - 1).Prime →
      1663 * (2 ^ i * 79 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      262753 ≤ 1663 * (2 ^ i * 79 ^ j) - 1 := by
  apply prime_forms (i0 := 8) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | (norm_num at hp)
  · exact fun _ => Or.inr (by decide)

private theorem forms2053 :
    ∀ i j : ℕ, (2053 * (2 ^ i * 79 ^ j) - 1).Prime →
      2053 * (2 ^ i * 79 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      262783 ≤ 2053 * (2 ^ i * 79 ^ j) - 1 := by
  apply prime_forms (i0 := 7) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | (norm_num at hp)
  · exact fun _ => Or.inr (by decide)

private theorem forms5023 :
    ∀ i j : ℕ, (5023 * (2 ^ i * 79 ^ j) - 1).Prime →
      5023 * (2 ^ i * 79 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      793633 ≤ 5023 * (2 ^ i * 79 ^ j) - 1 := by
  apply prime_forms (i0 := 8) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | (norm_num at hp)
  · exact fun _ => Or.inr (by decide)

private theorem forms10111 :
    ∀ i j : ℕ, (10111 * (2 ^ i * 79 ^ j) - 1).Prime →
      10111 * (2 ^ i * 79 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      1597537 ≤ 10111 * (2 ^ i * 79 ^ j) - 1 := by
  apply prime_forms (i0 := 8) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | (norm_num at hp)
  · exact fun _ => Or.inr (by decide)

private theorem parent13_hard {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 13 ∣ p + 1) (hsq : ¬ 13 * 13 ∣ p + 1)
    (hlarge : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 79 → r ≠ 13 → r ∣ p + 1 → 127 ≤ r) :
    p ∈ ({103, 1663, 2053} : Finset ℕ) ∨ 3301 ≤ p := by
  obtain ⟨Q, hQ⟩ := hd
  have hQ0 : Q ≠ 0 := by rintro rfl; omega
  by_cases hall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ Q → r = 79
  · obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq (M := Q) (z := 79) hQ0 hall
    have he : p = 13 * (2 ^ i * 79 ^ j) - 1 := by rw [hij] at hQ; omega
    rw [he]
    exact forms13 i j (he ▸ hp)
  · right
    push Not at hall
    obtain ⟨r, hr, hr2, hrQ, hrz⟩ := hall
    have hr13 : r ≠ 13 := by
      rintro rfl
      exact hsq (by rw [hQ]; exact mul_dvd_mul_left 13 hrQ)
    have hrp : r ∣ p + 1 := by rw [hQ]; exact Dvd.dvd.mul_left hrQ 13
    have hrl := hlarge r hr hr2 hrz hr13 hrp
    have hQev : 2 ∣ Q := by
      have hmod : (13 * Q) % 2 = 0 := by rw [← hQ]; omega
      rw [Nat.mul_mod] at hmod
      omega
    have hmul : 2 * r ∣ Q := (Nat.prime_two.coprime_iff_not_dvd.mpr
      (hr.odd_of_ne_two hr2).not_two_dvd_nat).mul_dvd_of_dvd_of_dvd hQev hrQ
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hQ0) hmul
    omega

private theorem simple_subset {P : Finset ℕ} (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P)
    (h13 : 13 ∈ P) (h127 : 127 ∈ P) : ({3, 5, 7, 13, 127} : Finset ℕ) ⊆ P := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem kill_small_extra {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 79 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 79 ^ e * ∏ p ∈ P, p)
    (hbase : ({3, 5, 7, 13, 127} : Finset ℕ) ⊆ P) (hrP : r ∈ P)
    (hrlo : 13 < r) (hrhi : r < 127) : False := by
  refine lower_kill hP (by norm_num : Nat.Prime 79) E
    (Finset.insert_subset hrP hbase) ?_
  have hrnot : r ∉ ({3, 5, 7, 13, 127} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [Finset.prod_insert hrnot, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  have hrq : (r : ℚ) ≤ 126 := by exact_mod_cast (show r ≤ 126 by omega)
  have hr0 : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  have hdiv : (1 : ℚ) / 126 ≤ 1 / r := one_div_le_one_div_of_le hr0 hrq
  have hcoef : (1 + 1 / ((3 : ℕ) : ℚ)) * ((1 + 1 / ((5 : ℕ) : ℚ)) *
      ((1 + 1 / ((7 : ℕ) : ℚ)) * ((1 + 1 / ((13 : ℕ) : ℚ)) *
        (1 + 1 / ((127 : ℕ) : ℚ))))) = 16384 / 8255 := by norm_num
  rw [hcoef]
  calc
    2 ≤ (1 + 1 / (126 : ℚ)) * (16384 / 8255) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add le_rfl hdiv) (by norm_num)

/-- Bound the leaves after removing the specified primes from the first two fibers. -/
private theorem zleaves_except_set {z s s2 : ℕ} {excluded : Finset ℕ} (hz : z.Prime) (hz5 : 5 ≤ z)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ excluded)
    (hs2 : ∀ k : ℕ, 1 ≤ k → k ≤ s2 → (2 ^ k * z ^ 2 - 1).Prime → 2 ^ k * z ^ 2 - 1 ∈ excluded) {L : Finset ℕ}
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
        obtain ⟨hxL, hxex, k, j, hk, hj, hkj⟩ := hT x hx2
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
          apply hxex
          rw [hx']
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

private theorem weight157_one (P : Finset ℕ) : 1 ≤ weight P 157 := by
  classical
  by_cases h157 : 157 ∈ P <;> by_cases h313 : 313 ∈ P <;>
    norm_num [weight, b157, b313, b5023, h157, h313]

private theorem weight631_one (P : Finset ℕ) : 1 ≤ weight P 631 := by
  classical
  by_cases h631 : 631 ∈ P <;> norm_num [weight, b631, h631]

private theorem leafBound_nonneg (P : Finset ℕ) : 0 ≤ leafBound P := by
  have h157 := zero_le_one.trans (weight157_one P)
  have h631 := zero_le_one.trans (weight631_one P)
  unfold leafBound tail b10111
  positivity

private theorem leaves79 {P L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 79)
    (hβ : ∀ x ∈ L, 1 ≤ weight P x ∧ weight P x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 79 ∣ x + 1), weight P x ≤ leafBound P := by
  classical
  let Q := L.filter (fun x => 79 ∣ x + 1)
  let S : Finset ℕ := {157, 631, 10111, 49927}
  let R := Q.filter (fun x => x ∉ S)
  have hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ 14 → (2 ^ k * 79 - 1).Prime →
      2 ^ k * 79 - 1 ∈ S := by
    intro k hk1 hk14 hp
    interval_cases k <;> first | decide | (norm_num at hp)
  have hsmall2 : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → (2 ^ k * 79 ^ 2 - 1).Prime →
      2 ^ k * 79 ^ 2 - 1 ∈ S := by
    intro k hk1 hk10 hp
    interval_cases k <;> first | decide | (norm_num at hp)
  have he : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ tail := by
    have h := zleaves_except_set (z := 79) (s := 14) (s2 := 10)
      (by norm_num) (by decide) hsmall hsmall2 hLp hleaf
    change ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ _ at h
    norm_num [tail] at h ⊢
    exact h
  have hsub : Q ⊆ S ∪ R := by
    intro x hx
    by_cases hmem : x ∈ S
    · exact Finset.mem_union_left _ hmem
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hmem⟩)
  have hRsub : R ⊆ L := fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have hdis : Disjoint S R := Finset.disjoint_left.mpr (fun x hx hxR =>
    (Finset.mem_filter.mp hxR).2 hx)
  let K := weight P 157 * (weight P 631 * (b10111 * (49928 / 49926)))
  have hK0 : 0 ≤ K := by
    have h1 := zero_le_one.trans (weight157_one P)
    have h2 := zero_le_one.trans (weight631_one P)
    unfold K b10111
    positivity
  have h10111 : weight P 10111 = b10111 := by norm_num [weight]
  have h49927 : weight P 49927 = (49928 / 49926 : ℚ) := by norm_num [weight]
  have hleft : ∏ x ∈ Q, weight P x ≤ K * ∏ x ∈ R, weight P x := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := weight P) hsub
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => by
        rcases Finset.mem_union.mp hx with hxS | hxR
        · change x ∈ ({157, 631, 10111, 49927} : Finset ℕ) at hxS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
          rcases hxS with rfl | rfl | rfl | rfl
          · exact weight157_one P
          · exact weight631_one P
          · rw [h10111]; norm_num [b10111]
          · rw [h49927]; norm_num
        · exact (hβ x (hRsub hxR)).1)
    rw [Finset.prod_union hdis] at h
    change _ ≤ (∏ x ∈ ({157, 631, 10111, 49927} : Finset ℕ), weight P x) *
      ∏ x ∈ R, weight P x at h
    rwa [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, h10111, h49927] at h
  have hright : ∏ x ∈ R, weight P x ≤ ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hRsub hx)).1)
      (fun x hx => (hβ x (hRsub hx)).2)
  exact hleft.trans (mul_le_mul_of_nonneg_left (hright.trans he) hK0)

private theorem kill157 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 79 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 79 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (h103 : 103 ∈ P) (h157 : 157 ∈ P) : False := by
  refine lower_kill hP (by norm_num : Nat.Prime 79) E
    (S := {3, 5, 7, 13, 103, 157}) ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num

private theorem kill313 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 79 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 79 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (h127 : 127 ∈ P) (h157 : 157 ∈ P) (h313 : 313 ∈ P) : False := by
  refine lower_kill hP (by norm_num : Nat.Prime 79) E
    (S := {3, 5, 7, 13, 127, 157, 313}) ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num

private theorem kill631 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 79 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 79 ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (h127 : 127 ∈ P) (h157 : 157 ∈ P) (h631 : 631 ∈ P) : False := by
  refine lower_kill hP (by norm_num : Nat.Prime 79) E
    (S := {3, 5, 7, 13, 127, 157, 631}) ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num

/-- The balance for the repeated prime 79 and the H2 residue of the 2-exponent
cannot hold at a 2-exponent of 22 or more. -/
theorem excludes_large_balance_z79 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 79 ∉ P)
    (E : (2 ^ m + 1) * (1 + 79 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 79 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : False := by
  classical
  have hz : Nat.Prime 79 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 79 ^ e → c ∈ ({79} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({79} : Finset ℕ) := by
    intro c hc h
    rw [Finset.mem_singleton.mp h] at hc
    exact hzP hc
  have hBd := weight_bounds hP
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({79} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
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
      rcases nx7 (z := 79) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7, hp]
      · refine far_step (c := 7) (N := 181) (by decide) hfar hwp ?_
        by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;> by_cases h127 : 127 ∈ P <;>
          norm_num [weight, b7, b13, b103, b823, b1663, hin, h103, h127]
    by_cases h13 : c = 13
    · subst c
      have hsq := F6 13 (by decide) (by decide) (hcz 13 hc) p hp
      have hbasic := nx13 (z := 79) (by decide) hpp hd hsq hl
      by_cases h103 : 103 ∈ P
      · rcases hbasic with rfl | hfar
        · norm_num [weight, b13, b103, h103]
        · exact far_step (c := 13) (N := 883) (by decide) hfar hwp
            (by norm_num [weight, b13, b103, b823, h103])
      · by_cases h127 : 127 ∈ P
        · have h7 := F1 7 (by decide) (by decide) (by decide) 13 hc (by decide)
          have hbase := simple_subset h3P h5P h7 hc h127
          have hlarge : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 79 → r ≠ 13 → r ∣ p + 1 → 127 ≤ r := by
            intro r hr hr2 hr79 hr13 hrd
            have hrnot : r ∉ ({79} : Finset ℕ) := by simpa using hr79
            have hrP := F1 r hr hr2 hrnot p hp hrd
            have hmin := hl r hr hr2 hrnot hrd
            by_contra! hlt
            exact kill_small_extra hP E hbase hrP (by omega) hlt
          rcases parent13_hard hpp hodd hd hsq hlarge with hnear | hfar
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hnear
            rcases hnear with rfl | rfl | rfl
            · exact (h103 hp).elim
            · norm_num [weight, b13, h103, h127]
            · norm_num [weight, b13, b1663, b2053, h103, h127]
          · exact far_step (c := 13) (N := 3301) (by decide) hfar hwp
              (by norm_num [weight, b13, b1663, h103, h127])
        · rcases hbasic with rfl | hfar
          · exact (h103 hp).elim
          · exact far_step (c := 13) (N := 883) (by decide) hfar hwp
              (by norm_num [weight, b13, h103, h127])
    by_cases h31 : c = 31
    · subst c
      rcases nx31 (z := 79) (by decide) hpp hd hl with rfl | hfar
      · norm_num [weight, b31, hc]
      · exact far_step (c := 31) (N := 991) (by decide) hfar hwp
          (by norm_num [weight, b31, b61, hc])
    by_cases h61 : c = 61
    · subst c
      exact far_step (c := 61) (N := 487) (by decide) (nx61 hpp hd) hwp
        (by norm_num [weight, b61])
    by_cases h103 : c = 103
    · subst c
      rcases parent103 hpp hodd hd hl with rfl | hfar
      · norm_num [weight, b103]
      · exact far_step (c := 103) (N := 1647) (by decide) hfar hwp
          (by norm_num [weight, b103, b823])
    by_cases h127 : c = 127
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 127) (by decide) hd
        (F6 127 (by norm_num) (by decide) (hcz 127 hc) p hp) hl (by decide) forms127
      exact far_step (c := 127) (N := 32511) (by decide)
        (hcases.resolve_left (by simp)) hwp (by norm_num [weight, b127, hc])
    by_cases h157 : c = 157
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 157) (by decide) hd
        (F6 157 (by norm_num) (by decide) (hcz 157 hc) p hp) hl (by decide) forms157
      rcases hcases with hnear | hfar
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hnear
        rcases hnear with rfl | rfl
        · norm_num [weight, b157, hc, hp]
        · by_cases h313 : 313 ∈ P <;>
            norm_num [weight, b157, b313, b5023, hc, h313]
      · refine far_step (c := 157) (N := 24805) (by decide) hfar hwp ?_
        by_cases h313 : 313 ∈ P <;>
          norm_num [weight, b157, b313, b5023, hc, h313]
    by_cases h313 : c = 313
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 313) (by decide) hd
        (F6 313 (by norm_num) (by decide) (hcz 313 hc) p hp) hl (by decide) forms313
      exact far_step (c := 313) (N := 2503) (by decide)
        (hcases.resolve_left (by simp)) hwp (by norm_num [weight, b313])
    by_cases h631 : c = 631
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 631) (by decide) hd
        (F6 631 (by norm_num) (by decide) (hcz 631 hc) p hp) hl (by decide) forms631
      exact far_step (c := 631) (N := 99697) (by decide)
        (hcases.resolve_left (by simp)) hwp (by norm_num [weight, b631, hc])
    by_cases h823 : c = 823
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 823) (by decide) hd
        (F6 823 (by norm_num) (by decide) (hcz 823 hc) p hp) hl (by decide) forms823
      exact far_step (c := 823) (N := 130033) (by decide)
        (hcases.resolve_left (by simp)) hwp (by norm_num [weight, b823])
    by_cases h1663 : c = 1663
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 1663) (by decide) hd
        (F6 1663 (by norm_num) (by decide) (hcz 1663 hc) p hp) hl (by decide) forms1663
      exact far_step (c := 1663) (N := 262753) (by decide)
        (hcases.resolve_left (by simp)) hwp (by norm_num [weight, b1663])
    by_cases h2053 : c = 2053
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 2053) (by decide) hd
        (F6 2053 (by norm_num) (by decide) (hcz 2053 hc) p hp) hl (by decide) forms2053
      exact far_step (c := 2053) (N := 262783) (by decide)
        (hcases.resolve_left (by simp)) hwp (by norm_num [weight, b2053])
    by_cases h5023 : c = 5023
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 5023) (by decide) hd
        (F6 5023 (by norm_num) (by decide) (hcz 5023 hc) p hp) hl (by decide) forms5023
      exact far_step (c := 5023) (N := 793633) (by decide)
        (hcases.resolve_left (by simp)) hwp (by norm_num [weight, b5023])
    by_cases h10111 : c = 10111
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 10111) (by decide) hd
        (F6 10111 (by norm_num) (by decide) (hcz 10111 hc) p hp) hl (by decide) forms10111
      exact far_step (c := 10111) (N := 1597537) (by decide)
        (hcases.resolve_left (by simp)) hwp (by norm_num [weight, b10111])
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h61, h103, h127, h157, h313,
      h631, h823, h1663, h2053, h5023, h10111])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight P) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 79 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight P x ∧
      weight P x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight P 3 * weight P 7 * weight P 31 * weight P 127) * ((8192 / 8190) * (32768 / 32767))
  have h31 : 1 ≤ weight P 31 := by by_cases hin : 31 ∈ P <;> norm_num [weight, b31, b61, hin]
  have h127 : 1 ≤ weight P 127 := by by_cases hin : 127 ∈ P <;> norm_num [weight, b127, hin]
  have h7 : 1 ≤ weight P 7 := by
    by_cases hin : 13 ∈ P <;> by_cases h103 : 103 ∈ P <;> by_cases h127 : 127 ∈ P <;>
      norm_num [weight, b7, b13, b103, b823, b1663, hin, h103, h127]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 79 ∣ x + 1), weight P x ≤ C := by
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
  have hZ := leaves79 (P := P) hL hleaf hβ
  have hC0 : 0 ≤ C := by
    unfold C
    have h3zero : (0 : ℚ) ≤ weight P 3 := by norm_num [weight]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h3zero (zero_le_one.trans h7))
      (zero_le_one.trans h31)) (zero_le_one.trans h127)) (by norm_num)
  have hX : ∏ x ∈ L, weight P x ≤ C * leafBound P := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 79 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 79 ^ 3 : ℕ) : ℚ) / ((79 ^ 3 : ℕ) : ℚ)) *
      (C * leafBound P) < 2 := by
    by_cases h13 : 13 ∈ P
    · have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
      have hn31 : 31 ∉ P := fun h => kill_7_13_31 hP hz E h3P h5P h7P h13 h
      by_cases h103 : 103 ∈ P
      · have hn127 : 127 ∉ P := fun h => kill_7_13_103_127 hP hz E h3P h5P h7P h13 h103 h
        have hn157 : 157 ∉ P := fun h => kill157 hP E h3P h5P h7P h13 h103 h
        by_cases h631 : 631 ∈ P <;>
          norm_num [C, leafBound, tail, weight, b7, b13, b103, b823, b10111, b631,
            h13, hn31, h103, hn127, hn157, h631]
      · by_cases h127 : 127 ∈ P
        · by_cases h157 : 157 ∈ P
          · have hn313 : 313 ∉ P := fun h => kill313 hP E h3P h5P h7P h13 h127 h157 h
            have hn631 : 631 ∉ P := fun h => kill631 hP E h3P h5P h7P h13 h127 h157 h
            norm_num [C, leafBound, tail, weight, b7, b13, b127, b1663, b157, b5023, b10111,
              h13, hn31, h103, h127, h157, hn313, hn631]
          · by_cases h631 : 631 ∈ P <;>
              norm_num [C, leafBound, tail, weight, b7, b13, b127, b1663, b631, b10111,
                h13, hn31, h103, h127, h157, h631]
        · by_cases h157 : 157 ∈ P <;> by_cases h313 : 313 ∈ P <;> by_cases h631 : 631 ∈ P <;>
            norm_num [C, leafBound, tail, weight, b7, b13, b157, b313, b5023, b631, b10111,
              h13, hn31, h103, h127, h157, h313, h631]
    · by_cases h31 : 31 ∈ P <;> by_cases h127 : 127 ∈ P <;> by_cases h157 : 157 ∈ P <;>
        by_cases h313 : 313 ∈ P <;> by_cases h631 : 631 ∈ P <;>
          norm_num [C, leafBound, tail, weight, b7, b31, b61, b127, b157, b313, b5023, b631, b10111,
            h13, h31, h127, h157, h313, h631]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (79 : ℕ)) (le_refl 79) he)
    hC0 (leafBound_nonneg P) (le_refl (leafBound P)) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The z=79 branch of H2 is bounded by 21. -/
theorem h2_z79_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 79)
    (he : n.factorization 79 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 79 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 79 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 79 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 79).mpr rfl).2.2
  have hzP : 79 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({79} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 79)
  exact excludes_large_balance_z79 hP hzP E h4 (by omega) (by omega)

end OMA.Erdos1052Z79

namespace Erdos1052.H2Z97Sources

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

private def powModFast (a m n : Nat) : Nat :=
  Nat.binaryRec (1 % m) (fun b _ r => if b then (r * r * a) % m else (r * r) % m) n

private theorem powModFast_spec (a m n : Nat) : powModFast a m n = a ^ n % m := by
  induction n using Nat.binaryRec with
  | zero => simp [powModFast]
  | bit b n ih =>
    unfold powModFast at ih ⊢
    have h := Nat.binaryRec_eq (zero := 1 % m)
      (bit := fun b _ r => if b then (r * r * a) % m else (r * r) % m) b n
      (Or.inl (by simp))
    rw [h, ih]
    cases b
    · have hb : n.bit false = n + n := by simp [Nat.bit, Nat.two_mul]
      rw [hb, pow_add]
      simp [Nat.mod_mul_mod]
    · have hb : n.bit true = n + n + 1 := by simp [Nat.bit, Nat.two_mul]
      rw [hb, pow_succ, pow_add]
      simp only [if_true]
      simp [Nat.mul_mod]

private theorem power_eq_one_iff {p a e : ℕ} :
    (a : ZMod p) ^ e = 1 ↔ powModFast a p e = 1 % p := by
  rw [powModFast_spec]
  simpa only [Nat.cast_pow, Nat.cast_one] using ZMod.natCast_eq_natCast_iff' (a ^ e) 1 p

private theorem no_power_factor_of_odd_period {a q d : ℕ} (hd : Odd d)
    (hpow : powModFast a q d = 1 % q) (hq : (-1 : ZMod q) ≠ 1) (i : ℕ) :
    ¬ q ∣ a ^ i + 1 := by
  intro hdiv
  have hzero := (ZMod.natCast_eq_zero_iff (a ^ i + 1) q).mpr hdiv
  push_cast at hzero
  have hneg : (a : ZMod q) ^ i = -1 := eq_neg_of_add_eq_zero_left hzero
  have hp : (a : ZMod q) ^ d = 1 := power_eq_one_iff.mpr hpow
  have hz : ((a : ZMod q) ^ i) ^ d = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hp, one_pow]
  rw [hneg, hd.neg_pow, one_pow] at hz
  exact hq hz

private theorem successor_of_mem {m e q : ℕ} {P : Finset ℕ}
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hq : q.Prime) (hqP : q ∈ P) (h2 : ¬ q ∣ 2 ^ m + 1) (hz : ¬ q ∣ 97 ^ e + 1) :
    ∃ p ∈ P, q ∣ p + 1 := by
  have hprod := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hqP).mul_left (2 ^ (m + 1) * 97 ^ e)
  rw [← E] at hprod
  rcases (hq.dvd_mul.mp hprod) with hpow | hprod
  · rcases hq.dvd_mul.mp hpow with hpow | hpow
    · exact (h2 hpow).elim
    · exact (hz (by simpa only [Nat.add_comm] using hpow)).elim
  · exact (Prime.dvd_finsetProd_iff hq.prime _).mp hprod

/-- These primes need a source among the simple-prime successors. -/
theorem must_have_source {m e q : ℕ} {P : Finset ℕ}
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hq : q ∈ ({103, 1543, 49663, 210943, 397303, 524287, 1197367, 3178423} : Finset ℕ))
    (hqP : q ∈ P) : ∃ p ∈ P, q ∣ p + 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply successor_of_mem E (by norm_num) hqP
  · exact no_power_factor_of_odd_period (a := 2) (q := 103) (d := 51) (by decide) (by decide) (by decide) m
  · exact no_power_factor_of_odd_period (a := 97) (q := 103) (d := 51) (by decide) (by decide) (by decide) e
  · exact no_power_factor_of_odd_period (a := 2) (q := 1543) (d := 771) (by decide) (by decide) (by decide) m
  · exact no_power_factor_of_odd_period (a := 97) (q := 1543) (d := 771) (by decide) (by decide) (by decide) e
  · exact no_power_factor_of_odd_period (a := 2) (q := 49663) (d := 8277) (by decide) (by decide) (by decide) m
  · exact no_power_factor_of_odd_period (a := 97) (q := 49663) (d := 2759) (by decide) (by decide) (by decide) e
  · exact no_power_factor_of_odd_period (a := 2) (q := 210943) (d := 35157) (by decide) (by decide) (by decide) m
  · exact no_power_factor_of_odd_period (a := 97) (q := 210943) (d := 105471) (by decide) (by decide) (by decide) e
  · exact no_power_factor_of_odd_period (a := 2) (q := 397303) (d := 198651) (by decide) (by decide) (by decide) m
  · exact no_power_factor_of_odd_period (a := 97) (q := 397303) (d := 198651) (by decide) (by decide) (by decide) e
  · exact no_power_factor_of_odd_period (a := 2) (q := 524287) (d := 19) (by decide) (by decide) (by decide) m
  · exact no_power_factor_of_odd_period (a := 97) (q := 524287) (d := 262143) (by decide) (by decide) (by decide) e
  · exact no_power_factor_of_odd_period (a := 2) (q := 1197367) (d := 598683) (by decide) (by decide) (by decide) m
  · exact no_power_factor_of_odd_period (a := 97) (q := 1197367) (d := 598683) (by decide) (by decide) (by decide) e
  · exact no_power_factor_of_odd_period (a := 2) (q := 3178423) (d := 1589211) (by decide) (by decide) (by decide) m
  · exact no_power_factor_of_odd_period (a := 97) (q := 3178423) (d := 1589211) (by decide) (by decide) (by decide) e

def saturated : Finset ℕ := {3, 5, 7, 13, 103, 193, 1543, 49663}

private theorem saturated_product :
    ∏ p ∈ saturated, (1 + 1 / (p : ℚ)) = 78928412672 / 39464454635 := by
  unfold saturated
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num

/-- In the saturated case any additional simple prime is at least `158939`. -/
theorem extra_prime_lower_bound {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hS : saturated ⊆ P) (hpP : p ∈ P) (hpS : p ∉ saturated) : 158939 ≤ p := by
  by_contra! hsmall
  apply lower_kill (S := insert p saturated) hP (by norm_num) E
  · exact Finset.insert_subset hpP hS
  rw [Finset.prod_insert hpS, saturated_product]
  have hq : (p : ℚ) ≤ 158938 := by exact_mod_cast (show p ≤ 158938 by omega)
  have hp : (0 : ℚ) < p := by exact_mod_cast (hP p hpP).1.pos
  calc
    (2 : ℚ) ≤ (1 + 1 / 158938) * (78928412672 / 39464454635) := by norm_num
    _ ≤ _ := by
      gcongr

/-- These two competing sources exceed the abundance budget when both are present. -/
theorem competing_sources_incompatible {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hS : saturated ⊆ P) (h1 : 210943 ∈ P) (h2 : 397303 ∈ P) : False := by
  apply lower_kill (S := insert 210943 (insert 397303 saturated)) hP (by norm_num) E
  · exact Finset.insert_subset h1 (Finset.insert_subset h2 hS)
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), saturated_product]
  norm_num

private theorem three_not_dvd_m {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (h103 : 103 ∈ P) : ¬ 3 ∣ m := by
  intro h3
  have hK : ∀ c : ℕ, c.Prime → c ∣ 97 ^ e → c ∈ ({97} : Finset ℕ) := by
    intro c hc hce
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
      (hc.dvd_of_dvd_pow hce))
  obtain ⟨-, -, -, hF, -, -, -, -⟩ := facts hP hK E
  have hform : m = (m / 12) * 12 + 6 := by omega
  have h13 : 13 ∣ 2 ^ m + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = 12 * j + 6 := ⟨m / 12, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  exact hF 13 (by norm_num) (by decide) (by decide) h13 103 h103 (by decide)

private theorem not_two_root_without_three {m q d : ℕ} (hm : ¬ 3 ∣ m)
    (hpow : powModFast 2 q (3 * d) = 1 % q)
    (hsmall : powModFast 2 q d ≠ 1 % q) : ¬ q ∣ 2 ^ m + 1 := by
  intro hdiv
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) q).mpr hdiv
  push_cast at hz
  have hminus : (2 : ZMod q) ^ m = -1 := eq_neg_of_add_eq_zero_left hz
  have hpow2 : (2 : ZMod q) ^ (2 * m) = 1 := by
    rw [Nat.mul_comm, pow_mul, hminus]
    simp
  have hord := orderOf_dvd_of_pow_eq_one hpow2
  have hord' := orderOf_dvd_of_pow_eq_one (power_eq_one_iff.mpr hpow)
  have hn : ¬ 3 ∣ orderOf (2 : ZMod q) := by
    intro h
    exact hm ((Nat.prime_three.dvd_mul.mp (h.trans hord)).resolve_left (by decide))
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm
  exact hsmall (power_eq_one_iff.mp (orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_left hord')))

private theorem not_z_root_of_odd_period_32 {e q d : ℕ}
    (he : 32 ∣ e) (hd : Odd d) (hpow : powModFast 97 q (32 * d) = 1 % q)
    (hq : (-1 : ZMod q) ≠ 1) : ¬ q ∣ 97 ^ e + 1 := by
  intro hdiv
  have hz := (ZMod.natCast_eq_zero_iff (97 ^ e + 1) q).mpr hdiv
  push_cast at hz
  have hm : (97 : ZMod q) ^ e = -1 := eq_neg_of_add_eq_zero_left hz
  obtain ⟨i, rfl⟩ := he
  have hp : (97 : ZMod q) ^ (32 * d) = 1 := power_eq_one_iff.mpr hpow
  have hz : ((97 : ZMod q) ^ (32 * i)) ^ d = 1 := by
    rw [← pow_mul, Nat.mul_assoc, Nat.mul_comm i d, ← Nat.mul_assoc, pow_mul, hp, one_pow]
  rw [hm, hd.neg_pow, one_pow] at hz
  exact hq hz

/-- Once `103` supplies `13`, these two larger primes also need a simple source. -/
theorem must_have_source_with_32_dvd {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ∣ e) (h103 : 103 ∈ P)
    (hq : q = 1048573 ∨ q = 29036173) (hqP : q ∈ P) : ∃ p ∈ P, q ∣ p + 1 := by
  have h3 := three_not_dvd_m hP E hm h103
  rcases hq with rfl | rfl
  all_goals apply successor_of_mem E (hP _ hqP).1 hqP
  · exact not_two_root_without_three (q := 1048573) (d := 349524) h3 (by decide) (by decide)
  · exact not_z_root_of_odd_period_32 (q := 1048573) (d := 13797) he (by decide) (by decide) (by decide)
  · exact not_two_root_without_three (q := 29036173) (d := 9678724) h3 (by decide) (by decide)
  · exact not_z_root_of_odd_period_32 (q := 29036173) (d := 2419681) he (by decide) (by decide) (by decide)



end Erdos1052.H2Z97Sources

namespace OMA.Erdos1052H2Bounds

def sixRemainingPrimes : Finset ℕ := {23, 41, 53, 83, 97, 199}

theorem bounded_on_79 : BoundedOn ({79} : Finset ℕ) := by
  refine ⟨21, ?_⟩
  intro n hn z _ hz hS he _ _ h4
  have hz' : z = 79 := Finset.mem_singleton.mp hz
  subst z
  exact OMA.Erdos1052Z79.h2_z79_bound hn hS he h4

/-- Ten repeated-prime choices in H2 have bounds of 21. A bound on
the six remaining primes suffices for H2. -/
theorem h2_from_six_remaining_primes :
    BoundedOn sixRemainingPrimes →
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro h
  have hm {A B : Finset ℕ} (hAB : A ⊆ B) (hB : BoundedOn B) : BoundedOn A := by
    obtain ⟨a, ha⟩ := hB
    exact ⟨a, fun n hn z hz hA => ha n hn z hz (hAB hA)⟩
  have hs : BoundedOn ({23, 41, 53, 83, 97} : Finset ℕ) := hm (by decide) h
  exact h2_from_seven_remaining_primes
    (bound_on_cover (target := remainingSmallPrimes) hs bounded_on_79 (by decide))
    (hm (by decide) h)

end OMA.Erdos1052H2Bounds

namespace OMA.Erdos1052H2Frontier

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 nx7 nx31 nx61 nx127 far_step zleaves_two table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)

private def b7 : ℚ := (8 / 7) * (182 / 180)
private def b61 : ℚ := (62 / 61) * (488 / 486)
private def b31 : ℚ := (32 / 31) * b61
private def b127 : ℚ := (128 / 127) * (4064 / 4062)

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 31 then b31 else if p = 61 then b61 else if p = 127 then b127 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, b7]
  by_cases h31 : p = 31
  · subst p; norm_num [weight, b31, b61]
  by_cases h61 : p = 61
  · subst p; norm_num [weight, b61]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h31, if_neg h61, if_neg h127]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem leaf_bounds {z : ℕ} (hzs : z = 23 ∨ z = 41 ∨ z = 53) {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) :
    ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (202851 / 200000 : ℚ) := by
  rcases hzs with rfl | rfl | rfl
  · refine (zleaves_two (z := 23) (s := 10) (q0 := 367) (q1 := 1471)
      (by norm_num) (by decide) (by decide) (by decide) ?_ hLp hleaf).trans ?_
    · intro k hk1 hk10 hp
      interval_cases k <;> first | (left; decide) | (right; decide) | norm_num at hp
    · norm_num
  · refine (zleaves_two (z := 41) (s := 9) (q0 := 163) (q1 := 1000000)
      (by norm_num) (by decide) (by decide) (by decide) ?_ hLp hleaf).trans ?_
    · intro k hk1 hk9 hp
      interval_cases k <;> first | (left; decide) | norm_num at hp
    · norm_num
  · refine (zleaves_two (z := 53) (s := 7) (q0 := 211) (q1 := 3391)
      (by norm_num) (by decide) (by decide) (by decide) ?_ hLp hleaf).trans ?_
    · intro k hk1 hk7 hp
      interval_cases k <;> first | (left; decide) | (right; decide) | norm_num at hp
    · norm_num

/-- In the 23, 41 and 53 cases of H2, whenever the 2-exponent is at least 22,
13 must be one of the simple prime divisors. -/
theorem thirteen_mem_of_large_balance {m e z : ℕ} {P : Finset ℕ}
    (hzs : z = 23 ∨ z = 41 ∨ z = 53)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : z ∉ P)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) : 13 ∈ P := by
  classical
  by_contra hn13
  have hz : z.Prime := by rcases hzs with rfl | rfl | rfl <;> norm_num
  have hz23 : 23 ≤ z := by omega
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by omega) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨-, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({z} : Finset ℕ) := fun c hc hcz =>
    hzP (Finset.mem_singleton.mp hcz ▸ hc)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({z} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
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
      rcases nx7 (z := z) (by omega) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · exact (hn13 hp).elim
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp (by norm_num [weight, b7])
    by_cases h31 : c = 31
    · subst c
      rcases nx31 (z := z) (by omega) hpp hd hl with rfl | hfar
      · norm_num [weight, b31]
      · exact far_step (c := 31) (N := 991) (by decide) hfar hwp
          (by norm_num [weight, b31, b61])
    by_cases h61 : c = 61
    · subst c
      exact far_step (c := 61) (N := 487) (by decide) (nx61 hpp hd) hwp
        (by norm_num [weight, b61])
    by_cases h127 : c = 127
    · subst c
      exact far_step (c := 127) (N := 4063) (by decide)
        (nx127 (z := z) (by omega) hpp hd hl) hwp (by norm_num [weight, b127])
    exact (hne (by simp [weight, h3, h5, h7, h31, h61, h127])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight 3 * weight 7 * weight 31 * weight 127) * ((8192 / 8190) * (32768 / 32767))
  have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), weight x ≤ C := by
    apply mersenne_bound_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · norm_num [weight, b7, b31, b61, b127]
  have hZ : ∏ x ∈ L.filter (fun x => z ∣ x + 1), weight x ≤ (202851 / 200000 : ℚ) := by
    refine (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx => (hβ x (Finset.mem_filter.mp hx).1).2)).trans ?_
    exact leaf_bounds hzs hL hf
  have hC0 : 0 ≤ C := by norm_num [C, weight, b7, b31, b61, b127]
  have hX : ∏ x ∈ L, weight x ≤ C * (202851 / 200000) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 23 ^ 3 : ℕ) : ℚ) / ((23 ^ 3 : ℕ) : ℚ)) *
      (C * (202851 / 200000)) < 2 := by norm_num [C, weight, b7, b31, b61, b127]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (23 : ℕ)) hz23 he)
    hC0 (by norm_num) (le_refl (202851 / 200000 : ℚ)) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- If (v_2(n)>21) in H2 for the three frontier primes, then (13) divides (n). -/
theorem thirteen_dvd_of_large_h2 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hzs : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (he : n.factorization z % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) : 13 ∣ n := by
  have hz : z.Prime := by rcases hzs with rfl | rfl | rfl <;> norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by omega) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS z).mpr rfl).2.2
  have hzP : z ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self z)
  have ht := thirteen_mem_of_large_balance hzs hP hzP E h4 (by omega) (by omega)
  exact (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1)).2.1

end OMA.Erdos1052H2Frontier


namespace OMA.Erdos1052H2Frontier

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 nx7 nx13 far_step table_close kk_le kill_7_13_31 kill_7_13_103_127)
open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)

private theorem parent13 {p z : ℕ} (hz : 17 ≤ z) (hp : p.Prime)
    (hd : 13 ∣ p + 1) (hsq : ¬ 13 * 13 ∣ p + 1)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({z} : Finset ℕ) →
      c ∣ p + 1 → 13 ≤ c)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h17 : ¬ 17 ∣ p + 1)
    (h43 : ¬ 43 ∣ p + 1) (h67 : ¬ 67 ∣ p + 1) :
    p = 103 ∨ p = 1663 ∨ 2053 ≤ p := by
  rcases nx13 hz hp hd hsq hl with rfl | hp883
  · exact Or.inl rfl
  right
  by_contra! hn
  obtain ⟨k, hk⟩ := hd
  have hklo : 68 ≤ k := by omega
  have hkhi : k ≤ 157 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;> first | omega | norm_num at hp

private theorem parent1663 {p : ℕ} (hp : p.Prime) (hd : 1663 ∣ p + 1) :
    9977 ≤ p := by
  by_contra! hn
  obtain ⟨k, hk⟩ := hd
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 5 := by omega
  obtain rfl : p = 1663 * k - 1 := by omega
  interval_cases k <;> norm_num at hp

private def b1663 : ℚ := (1664 / 1663) * (9978 / 9976)
private def b13 : ℚ := (14 / 13) * (2054 / 2052)
private def w7 : ℚ := (8 / 7) * b13

private def narrowWeight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then w7 else
    if p = 13 then b13 else if p = 1663 then b1663 else if p = 31 ∨ p = 127 then 1 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem narrow_weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) (h127 : p ≠ 127) :
    1 + 1 / (p : ℚ) ≤ narrowWeight p ∧ narrowWeight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [narrowWeight]
  by_cases h5 : p = 5
  · subst p; norm_num [narrowWeight]
  by_cases h7 : p = 7
  · subst p; norm_num [narrowWeight, w7, b13]
  by_cases h13 : p = 13
  · subst p; norm_num [narrowWeight, b13]
  by_cases h1663 : p = 1663
  · subst p; norm_num [narrowWeight, b1663]
  simp only [narrowWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h1663,
    h31, h127, or_self, if_false]
  exact ⟨one_add_le_B hp, le_rfl⟩

/-- For the three frontier primes and a 2-exponent at least 22, exactly
one of 103 and 127 is a simple divisor. -/
theorem simple_choices_of_large_balance {m e z : ℕ} {P : Finset ℕ}
    (hzs : z = 23 ∨ z = 41 ∨ z = 53)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : z ∉ P)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) :
    (103 ∈ P ∧ 127 ∉ P) ∨ (127 ∈ P ∧ 103 ∉ P) := by
  classical
  have hz : z.Prime := by rcases hzs with rfl | rfl | rfl <;> norm_num
  have hz23 : 23 ≤ z := by omega
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by omega) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({z} : Finset ℕ) := fun c hc hcz =>
    hzP (Finset.mem_singleton.mp hcz ▸ hc)
  have h13P := thirteen_mem_of_large_balance hzs hP hzP E hm4 hm he
  have h7P := F1 7 (by decide) (by decide) (by simp only [Finset.mem_singleton]; omega)
    13 h13P (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3P h5P h7P h13P h31
  by_cases h103 : 103 ∈ P
  · exact Or.inl ⟨h103, fun h127 => kill_7_13_103_127 hP hz E h3P h5P h7P h13P h103 h127⟩
  right
  refine ⟨?_, h103⟩
  by_contra h127
  have hn17 : 17 ∉ P := fun h => by
    have hbad := h3src 17 h (by decide)
    omega
  have hn11 : 11 ∉ P := fun h => by
    have hbad := h3src 11 h (by decide)
    omega
  have hn43 : 43 ∉ P := fun h =>
    hn11 (F1 11 (by decide) (by decide) (by simp only [Finset.mem_singleton]; omega) 43 h (by decide))
  have hn67 : 67 ∉ P := fun h =>
    hn17 (F1 17 (by decide) (by decide) (by simp only [Finset.mem_singleton]; omega) 67 h (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ narrowWeight p ∧
      narrowWeight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => narrow_weight_bounds (hP p hp).1.two_le
      (fun heq => hn31 (heq ▸ hp)) (fun heq => h127 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({z} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      narrowWeight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * narrowWeight p ≤ narrowWeight c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [narrowWeight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rcases nx7 (z := z) (by omega) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [narrowWeight, w7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp (by norm_num [narrowWeight, w7, b13])
    by_cases h13 : c = 13
    · subst c
      have hn3 : ¬ 3 ∣ p + 1 := by
        intro hd3
        have h5 := h3src p hp hd3
        subst p
        norm_num at hd
      have hd17 : ¬ 17 ∣ p + 1 := fun hd' =>
        hn17 (F1 17 (by decide) (by decide) (by simp only [Finset.mem_singleton]; omega) p hp hd')
      have hd43 : ¬ 43 ∣ p + 1 := fun hd' =>
        hn43 (F1 43 (by decide) (by decide) (by simp only [Finset.mem_singleton]; omega) p hp hd')
      have hd67 : ¬ 67 ∣ p + 1 := fun hd' =>
        hn67 (F1 67 (by decide) (by decide) (by simp only [Finset.mem_singleton]; omega) p hp hd')
      rcases parent13 (by omega) hpp hd (F6 13 (by decide) (by decide) (hcz 13 hc) p hp)
          hl hn3 (h5no p hp) hd17 hd43 hd67 with rfl | rfl | hfar
      · exact (h103 hp).elim
      · norm_num [narrowWeight, b1663, b13]
      · exact far_step (c := 13) (N := 2053) (by decide) hfar hwp (by norm_num [narrowWeight, b13])
    by_cases h1663 : c = 1663
    · subst c
      exact far_step (c := 1663) (N := 9977) (by decide) (parent1663 hpp hd) hwp
        (by norm_num [narrowWeight, b1663])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h127' : c ≠ 127 := fun heq => h127 (heq ▸ hc)
    exact (hne (by simp [narrowWeight, h3, h5, h7, h13, h1663, h31, h127'])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E narrowWeight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ narrowWeight x ∧
      narrowWeight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (narrowWeight 3 * narrowWeight 7 * narrowWeight 31 * narrowWeight 127) *
    ((8192 / 8190) * (32768 / 32767))
  have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), narrowWeight x ≤ C := by
    apply mersenne_bound_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · norm_num [narrowWeight, w7, b13]
  have hZ : ∏ x ∈ L.filter (fun x => z ∣ x + 1), narrowWeight x ≤ (202851 / 200000 : ℚ) := by
    refine (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx => (hβ x (Finset.mem_filter.mp hx).1).2)).trans ?_
    exact leaf_bounds hzs hL hf
  have hC0 : 0 ≤ C := by norm_num [C, narrowWeight, w7, b13]
  have hX : ∏ x ∈ L, narrowWeight x ≤ C * (202851 / 200000) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 23 ^ 3 : ℕ) : ℚ) / ((23 ^ 3 : ℕ) : ℚ)) *
      (C * (202851 / 200000)) < 2 := by norm_num [C, narrowWeight, w7, b13]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (23 : ℕ)) hz23 he)
    hC0 (by norm_num) (le_refl (202851 / 200000 : ℚ)) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- If a frontier prime occurs with 2-exponent greater than 21 in H2,
exactly one of 103 and 127 divides the number. -/
theorem simple_choices_of_large_h2 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hzs : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (he : n.factorization z % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) :
    (103 ∣ n ∧ ¬ 127 ∣ n) ∨ (127 ∣ n ∧ ¬ 103 ∣ n) := by
  have hz : z.Prime := by rcases hzs with rfl | rfl | rfl <;> norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by omega) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS z).mpr rfl).2.2
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have hzP : z ∉ P := fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self z)
  have div_iff {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hpz : p ≠ z) : p ∈ P ↔ p ∣ n := by
    constructor
    · intro hmem
      exact (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).1)).2.1
    · intro hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, ?_⟩, ?_⟩
      · exact Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩
      · exact fun hs => hpz (Finset.mem_singleton.mp hs)
  have d103 := div_iff (by norm_num : Nat.Prime 103) (by decide) (by omega)
  have d127 := div_iff (by norm_num : Nat.Prime 127) (by decide) (by omega)
  rw [← d103, ← d127]
  exact simple_choices_of_large_balance hzs hP hzP E h4 (by omega) (by omega)

end OMA.Erdos1052H2Frontier

namespace OMA.Erdos1052H2Bounds

def fiveRemainingPrimes : Finset ℕ := {23, 41, 53, 97, 199}

theorem bounded_on_83 : BoundedOn ({83} : Finset ℕ) := by
  refine ⟨21, ?_⟩
  intro n hn z _ hz hS he _ _ h4
  have hz' : z = 83 := Finset.mem_singleton.mp hz
  subst z
  exact OMA.Erdos1052Z83.h2_z83_bound hn hS he h4

/-- Eleven repeated-prime choices in H2 have bounds of 21. A bound
on 23, 41, 53, 97 and 199 suffices for H2. -/
theorem h2_from_five_remaining_primes :
    BoundedOn fiveRemainingPrimes →
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro h
  exact h2_from_six_remaining_primes
    (bound_on_cover (target := sixRemainingPrimes) h bounded_on_83 (by decide))

end OMA.Erdos1052H2Bounds

namespace OMA.Erdos1052Z23

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 kill_7_13_103_127 nx7 nx13 far_step kept_parent_form
    far_of_small table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)
open OMA.Erdos1052H2Frontier
  (thirteen_mem_of_large_balance simple_choices_of_large_h2 parent13 parent1663)

private def b13 : ℚ := (14 / 13) * (2054 / 2052)
private def b7 : ℚ := (8 / 7) * b13
private def b127 : ℚ := (128 / 127) * (32512 / 32510)
private def b1663 : ℚ := (1664 / 1663) * (9978 / 9976)
private def b733 : ℚ := (734 / 733) * (23456 / 23454)
private def b367 : ℚ := (368 / 367) * b733

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 13 then b13 else if p = 31 then 1 else if p = 127 then b127 else
    if p = 1663 then b1663 else if p = 733 then b733 else if p = 367 then b367 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def tail : ℚ :=
  (376832 / 376830) * ((541696 / 541694) * ((1557376 / 1557374) * (23 ^ 4 / (23 ^ 4 - 3))))

private def initialLeafWeight : ℚ :=
  b367 * ((1472 / 1470) * ((94208 / 94206) *
    ((4232 / 4230) * ((16928 / 16926) * (194672 / 194670)))))

private def leafBound : ℚ := initialLeafWeight * tail

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (hn31 : p ≠ 31) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, b7, b13]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, b13]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127]
  by_cases h1663 : p = 1663
  · subst p; norm_num [weight, b1663]
  by_cases h733 : p = 733
  · subst p; norm_num [weight, b733]
  by_cases h367 : p = 367
  · subst p; norm_num [weight, b367, b733]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg hn31,
    if_neg h127, if_neg h1663, if_neg h733, if_neg h367]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem kept_parent_cases {p c N : ℕ} {near : Finset ℕ}
    (hp : p.Prime) (hodd : p % 2 = 1) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hl : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({23} : Finset ℕ) → t ∣ p + 1 → c ≤ t)
    (hN : N + 1 ≤ 2 * c * (c + 1))
    (hforms : ∀ i j : ℕ, (c * (2 ^ i * 23 ^ j) - 1).Prime →
      c * (2 ^ i * 23 ^ j) - 1 ∈ near ∨ N ≤ c * (2 ^ i * 23 ^ j) - 1) :
    p ∈ near ∨ N ≤ p := by
  rcases kept_parent_form (z := 23) hc hc2 hd hsq hodd hl with ⟨i, j, hij⟩ | hbig
  · have he : p = c * (2 ^ i * 23 ^ j) - 1 := by omega
    rw [he]
    exact hforms i j (he ▸ hp)
  · exact Or.inr (by omega)

private theorem parent_forms {c N i0 i1 : ℕ} {near : Finset ℕ}
    (hc : 3 ≤ c) (hcodd : c % 2 = 1)
    (hN0 : N + 1 ≤ c * 2 ^ i0) (hN1 : N + 1 ≤ c * (2 ^ i1 * 23))
    (hN2 : N + 1 ≤ c * (2 * 23 ^ 2))
    (hs0 : ∀ i : ℕ, i < i0 → (c * 2 ^ i - 1).Prime → c * 2 ^ i - 1 ∈ near)
    (hs1 : ∀ i : ℕ, i < i1 → (c * (2 ^ i * 23) - 1).Prime → c * (2 ^ i * 23) - 1 ∈ near) :
    ∀ i j : ℕ, (c * (2 ^ i * 23 ^ j) - 1).Prime →
      c * (2 ^ i * 23 ^ j) - 1 ∈ near ∨ N ≤ c * (2 ^ i * 23 ^ j) - 1 := by
  intro i j hp
  by_cases hj0 : j = 0
  · subst j
    rw [pow_zero, mul_one] at hp ⊢
    by_cases hi : i < i0
    · exact Or.inl (hs0 i hi hp)
    · right
      have hpow : 2 ^ i0 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h := hN0.trans (Nat.mul_le_mul_left c hpow)
      omega
  by_cases hj1 : j = 1
  · subst j
    rw [pow_one] at hp ⊢
    by_cases hi : i < i1
    · exact Or.inl (hs1 i hi hp)
    · right
      have hpow : 2 ^ i1 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h := hN1.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul_right 23 hpow))
      omega
  by_cases hi : i = 0
  · subst i
    rw [pow_zero, one_mul] at hp ⊢
    exfalso
    have hodd : (c * 23 ^ j) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hcodd]
      norm_num
    have hzj : 23 ≤ (23 : ℕ) ^ j := Nat.le_self_pow hj0 23
    have hbig : 3 * 3 ≤ c * 23 ^ j := Nat.mul_le_mul hc (le_trans (by decide) hzj)
    rcases hp.eq_two_or_odd with h2 | h2 <;> omega
  right
  have h2i : 2 ≤ (2 : ℕ) ^ i :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hzj : (23 : ℕ) ^ 2 ≤ 23 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have h := hN2.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul h2i hzj))
  omega

private theorem forms127 :
    ∀ i j : ℕ, (127 * (2 ^ i * 23 ^ j) - 1).Prime →
      127 * (2 ^ i * 23 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨ 32511 ≤ 127 * (2 ^ i * 23 ^ j) - 1 := by
  apply parent_forms (i0 := 8) (i1 := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem forms367 :
    ∀ i j : ℕ, (367 * (2 ^ i * 23 ^ j) - 1).Prime →
      367 * (2 ^ i * 23 ^ j) - 1 ∈ ({733} : Finset ℕ) ∨ 11743 ≤ 367 * (2 ^ i * 23 ^ j) - 1 := by
  apply parent_forms (i0 := 5) (i1 := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    have hi0 : i = 0 := by omega
    subst i
    norm_num at hp

private theorem forms733 :
    ∀ i j : ℕ, (733 * (2 ^ i * 23 ^ j) - 1).Prime →
      733 * (2 ^ i * 23 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨ 23455 ≤ 733 * (2 ^ i * 23 ^ j) - 1 := by
  intro i j hp
  right
  refine far_of_small (z := 23) (q0 := 733) (i0 := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ i j hp
  intro k hk
  interval_cases k <;> norm_num

private def exceptions : Finset ℕ := {367, 1471, 94207, 4231, 16927, 194671}

/-- In the first three powers of 23, the listed primes account for the small leaves. -/
private theorem tail_bound {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ exceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 23 ^ j) :
    ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ tail := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 4
  let D := fun j => R.filter (fun x => g x = j)
  let B := fun x : ℕ => (((x : ℚ) + 1) / ((x : ℚ) - 1))
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, B x = ∏ j ∈ ({1, 2, 3, 4} : Finset ℕ), ∏ x ∈ D j, B x :=
    (Finset.prod_fiberwise_of_maps_to hmap B).symm
  have hL {j s : ℕ} (hj : j < 4)
      (hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * 23 ^ j - 1).Prime → 2 ^ k * 23 ^ j - 1 ∈ exceptions)
      (hpos : 3 ≤ 2 ^ s * 23 ^ j) :
      ∏ x ∈ D j, B x ≤ ((2 ^ s * 23 ^ j : ℕ) : ℚ) / (((2 ^ s * 23 ^ j : ℕ) : ℚ) - 2) := by
    apply fiber_bound hpos
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = j := by
      change min (J x) 4 = j at hgj
      omega
    obtain ⟨hk, -, he⟩ := hKJ x hxR
    rw [hjx] at he
    have hs : s < K x := by
      by_contra! hk'
      have hx' : x = 2 ^ K x * 23 ^ j - 1 := by omega
      apply hRex x hxR
      rw [hx']
      exact hsmall (K x) hk hk' (hx' ▸ hRp x hxR)
    refine ⟨K x - s, by omega, ?_⟩
    rw [he, ← mul_assoc, ← pow_add]
    congr 2
    omega
  have h1 := hL (j := 1) (s := 14) (by decide) (by
    intro k hk hks hp
    interval_cases k <;> first | decide | norm_num at hp) (by decide)
  have h2 := hL (j := 2) (s := 10) (by decide) (by
    intro k hk hks hp
    interval_cases k <;> first | decide | norm_num at hp) (by decide)
  have h3 := hL (j := 3) (s := 7) (by decide) (by
    intro k hk hks hp
    interval_cases k <;> first | decide | norm_num at hp) (by decide)
  have h4 : ∏ x ∈ D 4, B x ≤ (23 : ℚ) ^ 4 / ((23 : ℚ) ^ 4 - 3) := by
    apply zleaf_bound (z := 23) (by decide) 4 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 4 = 4 at hgj
    obtain ⟨hk, -, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, B x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le
  change (∏ x ∈ R, B x) ≤ tail
  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num at h1 h2 h3 h4
  have h := mul_le_mul h1 (mul_le_mul h2 (mul_le_mul h3 h4 (hn 4) (by norm_num))
    (mul_nonneg (hn 3) (hn 4)) (by norm_num)) (mul_nonneg (hn 2) (mul_nonneg (hn 3) (hn 4))) (by norm_num)
  norm_num [tail] at h ⊢
  exact h

private theorem leaves23 {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23)
    (hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight x ≤ leafBound := by
  classical
  let Q := L.filter (fun x => 23 ∣ x + 1)
  let R := Q.filter (fun x => x ∉ exceptions)
  have hRsub : R ⊆ L := fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have htail := tail_bound (fun x hx => (hLp x (hRsub hx)).1)
    (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun x hx => by
      have hxL := hRsub hx
      have hz := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 23)
        (by omega) (hleaf x hxL)
      refine ⟨k, j, ?_, ?_, he⟩
      · by_contra! hk
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at he
        have ho := (hLp x hxL).1.eq_two_or_odd.resolve_left (hLp x hxL).2
        have hzo : (23 ^ j : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
        omega
      · by_contra! hj
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero, mul_one] at he
        rw [he] at hz
        have hprim : Nat.Prime 23 := by norm_num
        have hh := (Nat.prime_dvd_prime_iff_eq hprim Nat.prime_two).mp (hprim.dvd_of_dvd_pow hz)
        omega)
  have hsub : Q ⊆ exceptions ∪ R := by
    intro x hx
    by_cases hm : x ∈ exceptions
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hm⟩)
  have hdis : Disjoint exceptions R := Finset.disjoint_left.mpr (fun x hx hxR =>
    (Finset.mem_filter.mp hxR).2 hx)
  have hK : ∏ x ∈ exceptions, weight x = initialLeafWeight := by
    unfold exceptions
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [initialLeafWeight, weight]
  have hleft : ∏ x ∈ Q, weight x ≤ initialLeafWeight * ∏ x ∈ R, weight x := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := weight) hsub
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => by
        rcases Finset.mem_union.mp hx with hxE | hxR
        · simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hxE
          rcases hxE with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight, b367, b733]
        · exact (hβ x (hRsub hxR)).1)
    rwa [Finset.prod_union hdis, hK] at h
  have hright : ∏ x ∈ R, weight x ≤ ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hRsub hx)).1)
      (fun x hx => (hβ x (hRsub hx)).2)
  exact hleft.trans (mul_le_mul_of_nonneg_left (hright.trans htail) (by norm_num [initialLeafWeight, b367, b733]))

/-- For the repeated prime 23, the H2 balance at 2-exponent at least 22
excludes 127 as a simple prime divisor. -/
theorem excludes_large_balance_z23_with_127 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 23 ∉ P)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h127P : 127 ∈ P) : False := by
  classical
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({23} : Finset ℕ) := fun c hc hcz =>
    hzP (Finset.mem_singleton.mp hcz ▸ hc)
  have h13P := thirteen_mem_of_large_balance (Or.inl rfl) hP hzP E hm4 hm he
  have h7P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3P h5P h7P h13P h31
  have h103 : 103 ∉ P := fun h => kill_7_13_103_127 hP hz E h3P h5P h7P h13P h h127P
  have hn17 : 17 ∉ P := fun h => by
    have hbad := h3src 17 h (by decide)
    omega
  have hn11 : 11 ∉ P := fun h => by
    have hbad := h3src 11 h (by decide)
    omega
  have hn43 : 43 ∉ P := fun h => hn11 (F1 11 (by decide) (by decide) (by decide) 43 h (by decide))
  have hn67 : 67 ∉ P := fun h => hn17 (F1 17 (by decide) (by decide) (by decide) 67 h (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p hp =>
    weight_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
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
      rcases nx7 (z := 23) (by decide) hpp hd
          (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp (by norm_num [weight, b7, b13])
    by_cases h13 : c = 13
    · subst c
      have hn3 : ¬ 3 ∣ p + 1 := by
        intro hd3
        have h5 := h3src p hp hd3
        subst p
        norm_num at hd
      have hd17 : ¬ 17 ∣ p + 1 := fun hd' => hn17 (F1 17 (by decide) (by decide) (by decide) p hp hd')
      have hd43 : ¬ 43 ∣ p + 1 := fun hd' => hn43 (F1 43 (by decide) (by decide) (by decide) p hp hd')
      have hd67 : ¬ 67 ∣ p + 1 := fun hd' => hn67 (F1 67 (by decide) (by decide) (by decide) p hp hd')
      rcases parent13 (z := 23) (by decide) hpp hd (F6 13 (by decide) (by decide) (hcz 13 hc) p hp)
          hl hn3 (h5no p hp) hd17 hd43 hd67 with rfl | rfl | hfar
      · exact (h103 hp).elim
      · norm_num [weight, b1663, b13]
      · exact far_step (c := 13) (N := 2053) (by decide) hfar hwp (by norm_num [weight, b13])
    by_cases h1663 : c = 1663
    · subst c
      exact far_step (c := 1663) (N := 9977) (by decide) (parent1663 hpp hd) hwp
        (by norm_num [weight, b1663])
    by_cases h127 : c = 127
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 127) (by decide) hd
        (F6 127 (by norm_num) (by decide) (hcz 127 hc) p hp) hl (by decide) forms127
      exact far_step (c := 127) (N := 32511) (by decide) (hcases.resolve_left (by simp)) hwp
        (by norm_num [weight, b127])
    by_cases h733 : c = 733
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 733) (by decide) hd
        (F6 733 (by norm_num) (by decide) (hcz 733 hc) p hp) hl (by decide) forms733
      exact far_step (c := 733) (N := 23455) (by decide) (hcases.resolve_left (by simp)) hwp
        (by norm_num [weight, b733])
    by_cases h367 : c = 367
    · subst c
      have hcases := kept_parent_cases hpp hodd (by norm_num : Nat.Prime 367) (by decide) hd
        (F6 367 (by norm_num) (by decide) (hcz 367 hc) p hp) hl (by decide) forms367
      rcases hcases with hnear | hfar
      · rw [Finset.mem_singleton.mp hnear]
        norm_num [weight, b367]
      · exact far_step (c := 367) (N := 11743) (by decide) hfar hwp (by norm_num [weight, b367, b733])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h127, h1663, h733, h367])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight 3 * weight 7 * weight 31 * weight 127) * ((8192 / 8190) * (32768 / 32767))
  have hM : ∏ x ∈ L.filter (fun x => ¬ 23 ∣ x + 1), weight x ≤ C := by
    apply mersenne_bound_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · norm_num [weight, b7, b13, b127]
  have hZ := leaves23 hL hf hβ
  have hC0 : 0 ≤ C := by norm_num [C, weight, b7, b13, b127]
  have hX : ∏ x ∈ L, weight x ≤ C * leafBound := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 23 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 23 ^ 3 : ℕ) : ℚ) / ((23 ^ 3 : ℕ) : ℚ)) *
      (C * leafBound) < 2 := by
    norm_num [C, weight, b7, b13, b127, leafBound, initialLeafWeight, b367, b733, tail]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (23 : ℕ)) (le_refl 23) he)
    hC0 (by norm_num [leafBound, initialLeafWeight, b367, b733, tail]) (le_refl leafBound) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The 2-exponent is at most 21 in the H2 case with repeated prime 23 and 127 dividing n. -/
theorem h2_z23_127_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (h127 : 127 ∣ n) : padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 23 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 23).mpr rfl).2.2
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have hzP : 23 ∉ P := fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 23)
  have hmem127 : 127 ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨by norm_num, h127, h.2.ne'⟩⟩, by decide⟩
  exact excludes_large_balance_z23_with_127 hP hzP E h4 (by omega) (by omega) hmem127

/-- The remaining large case for repeated prime 23 has 103 as a simple divisor. -/
theorem h2_z23_large_requires_103 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) : 103 ∣ n ∧ ¬ 127 ∣ n := by
  rcases simple_choices_of_large_h2 h (Or.inl rfl) hS he h4 ha with h103 | h127
  · exact h103
  · have hbound := h2_z23_127_bound h hS he h4 h127.1
    omega

end OMA.Erdos1052Z23

namespace OMA.Erdos1052Z41

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 lower_kill kill_7_13_31 kill_7_13_103_127 nx7 nx13 nx103 far_step
    zleaves_except2 table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)

private def b103 : ℚ := (104 / 103) * (824 / 822)
private def b13 : ℚ := (14 / 13) * b103
private def b7 : ℚ := (8 / 7) * b13
private def leafCap : ℚ := (68921 / 68918) * ((1681 / 1679) * (20992 / 20990))

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 13 then b13 else if p = 103 then b103 else if p = 31 ∨ p = 127 then 1 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) (h127 : p ≠ 127) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, b7, b13, b103]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, b13, b103]
  by_cases h103 : p = 103
  · subst p; norm_num [weight, b103]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h103,
    h31, h127, or_self, if_false]
  exact ⟨one_add_le_B hp, le_rfl⟩

/-- For the repeated prime 41, a simple divisor 103 forces the H2 2-exponent below 22. -/
theorem excludes_large_balance_z41_of_103 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h103P : 103 ∈ P) : False := by
  classical
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({41} : Finset ℕ) := fun c hc hcz =>
    hzP (Finset.mem_singleton.mp hcz ▸ hc)
  have h13P : 13 ∈ P := F1 13 (by decide) (by decide) (by decide) 103 h103P (by decide)
  have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3P h5P h7P h13P h31
  have hn127 : 127 ∉ P := fun h127 => kill_7_13_103_127 hP hz E h3P h5P h7P h13P h103P h127
  have hn163 : 163 ∉ P := by
    intro h163
    have hS : ({3, 5, 7, 13, 103, 163} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact lower_kill hP hz E hS (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le
      (fun heq => hn31 (heq ▸ hp)) (fun heq => hn127 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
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
      rcases nx7 (z := 41) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp (by norm_num [weight, b7, b13, b103])
    by_cases h13 : c = 13
    · subst c
      rcases nx13 (z := 41) (by decide) hpp hd
        (F6 13 (by decide) (by decide) (hcz 13 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b13]
      · exact far_step (c := 13) (N := 883) (by decide) hfar hwp (by norm_num [weight, b13, b103])
    by_cases h103 : c = 103
    · subst c
      exact far_step (c := 103) (N := 823) (by decide)
        (nx103 (z := 41) (by decide) hpp hd hl) hwp (by norm_num [weight, b103])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h127 : c ≠ 127 := fun heq => hn127 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h103, h31, h127])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight 3 * weight 7 * weight 31 * weight 127) * ((8192 / 8190) * (32768 / 32767))
  have hM : ∏ x ∈ L.filter (fun x => ¬ 41 ∣ x + 1), weight x ≤ C := by
    apply mersenne_bound_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · norm_num [weight, b7, b13, b103]
  have hZ : ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight x ≤ leafCap := by
    refine (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx => (hβ x (Finset.mem_filter.mp hx).1).2)).trans ?_
    have hsmall {k : ℕ} (hk : 1 ≤ k) (hk9 : k ≤ 9) (hp : (2 ^ k * 41 - 1).Prime) :
        2 ^ k * 41 - 1 = 163 := by
      interval_cases k <;> first | decide | norm_num at hp
    have h := zleaves_except2 (z := 41) (s := 9) (s2 := 0) (q0 := 163) hz (by decide)
        (fun _ => hsmall) (by omega) hL hf
    have hEq : (L.filter (fun x => 41 ∣ x + 1)).filter (fun x => ¬ x = 163) =
        L.filter (fun x => 41 ∣ x + 1) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · exact And.left
      rintro ⟨hp, hd⟩
      exact ⟨⟨hp, hd⟩, fun heq => hn163 (heq ▸ hLP hp)⟩
    rw [hEq] at h
    norm_num [leafCap] at h ⊢
    exact h
  have hC0 : 0 ≤ C := by norm_num [C, weight, b7, b13, b103]
  have hX : ∏ x ∈ L, weight x ≤ C * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 41 ^ 3 : ℕ) : ℚ) / ((41 ^ 3 : ℕ) : ℚ)) *
      (C * leafCap) < 2 := by norm_num [C, weight, b7, b13, b103, leafCap]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he)
    hC0 (by norm_num [leafCap]) (le_refl leafCap) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- With repeated prime 41, any H2 number with 2-exponent above 21
is divisible by 127 and has no factor 103. -/
theorem divisor_127_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) : 127 ∣ n ∧ ¬ 103 ∣ n := by
  rcases OMA.Erdos1052H2Frontier.simple_choices_of_large_h2 h (Or.inr (Or.inl rfl)) hS he h4 ha with
    ⟨h103, _⟩ | ht
  · exfalso
    have hz : Nat.Prime 41 := by norm_num
    obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
    have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
    obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
    rw [Nat.factorization_def n Nat.prime_two] at E
    have he2 : 2 ≤ n.factorization 41 :=
      (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
    have hzP : 41 ∉ P := fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 41)
    have h103P : 103 ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h103, h.2.ne'⟩⟩,
        by decide⟩
    exact excludes_large_balance_z41_of_103 hP hzP E h4 (by omega) (by omega) h103P
  · exact ht

end OMA.Erdos1052Z41

namespace OMA.Erdos1052Z53

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 lower_kill kill_7_13_31 kill_7_13_103_127 nx7 nx13 far_step
    kept_parent_form table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)

private def b6781 : ℚ := (6782 / 6781) * (54248 / 54246)
private def b3391 : ℚ := (3392 / 3391) * b6781
private def b13567 : ℚ := (13568 / 13567) * (54268 / 54266)
private def b211 : ℚ := (212 / 211) * (54016 / 54014)
private def leafTail : ℚ := (148877 / 148874) * ((719104 / 719102) * (217088 / 217086))

private noncomputable def b103 (P : Finset ℕ) : ℚ := by
  classical
  exact (104 / 103) * (if 823 ∈ P then 824 / 822 else 13184 / 13182)

private noncomputable def b13 (P : Finset ℕ) : ℚ := (14 / 13) * b103 P
private noncomputable def b7 (P : Finset ℕ) : ℚ := (8 / 7) * b13 P

private noncomputable def weight (P : Finset ℕ) (p : ℕ) : ℚ := by
  classical
  exact if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 P else
    if p = 13 then b13 P else if p = 103 then b103 P else if p = 31 ∨ p = 127 then 1 else
    if p = 211 then (if 211 ∈ P then b211 else 1) else if p = 3391 then b3391 else
    if p = 6781 then b6781 else if p = 13567 then b13567 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} {P : Finset ℕ} (hp : 2 ≤ p) (hpP : p ∈ P)
    (h31 : p ≠ 31) (h127 : p ≠ 127) :
    1 + 1 / (p : ℚ) ≤ weight P p ∧ weight P p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  classical
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p
    by_cases h823 : 823 ∈ P <;> norm_num [weight, b7, b13, b103, h823]
  by_cases h13 : p = 13
  · subst p
    by_cases h823 : 823 ∈ P <;> norm_num [weight, b13, b103, h823]
  by_cases h103 : p = 103
  · subst p
    by_cases h823 : 823 ∈ P <;> norm_num [weight, b103, h823]
  by_cases h211 : p = 211
  · subst p; norm_num [weight, b211, hpP]
  by_cases h3391 : p = 3391
  · subst p; norm_num [weight, b3391, b6781]
  by_cases h6781 : p = 6781
  · subst p; norm_num [weight, b6781]
  by_cases h13567 : p = 13567
  · subst p; norm_num [weight, b13567]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h103,
    h31, h127, or_self, if_false, if_neg h211, if_neg h3391, if_neg h6781, if_neg h13567]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem pure_cases {c R I J k : ℕ} (hI : R ≤ 2 ^ I) (hJ : R ≤ 53 ^ J)
    (hsmall : ∀ i j : ℕ, i < I → j < J → (c * (2 ^ i * 53 ^ j) - 1).Prime →
      c * (2 ^ i * 53 ^ j) - 1 = k ∨ c * R - 1 ≤ c * (2 ^ i * 53 ^ j) - 1)
    (i j : ℕ) (hp : (c * (2 ^ i * 53 ^ j) - 1).Prime) :
    c * (2 ^ i * 53 ^ j) - 1 = k ∨ c * R - 1 ≤ c * (2 ^ i * 53 ^ j) - 1 := by
  by_cases hi : I ≤ i
  · right
    have ht := hI.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi)
    have hle := ht.trans (Nat.le_mul_of_pos_right (2 ^ i) (by positivity : 0 < 53 ^ j))
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_left c hle) 1
  by_cases hj : J ≤ j
  · right
    have ht := hJ.trans (Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hj)
    have hle := ht.trans (Nat.le_mul_of_pos_left (53 ^ j) (by positivity : 0 < 2 ^ i))
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_left c hle) 1
  exact hsmall i j (by omega) (by omega) hp

private theorem parent_cases {p c R k : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hl : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({53} : Finset ℕ) → t ∣ p + 1 → c ≤ t)
    (hR : c * R ≤ 2 * c * (c + 1))
    (hforms : ∀ i j : ℕ, (c * (2 ^ i * 53 ^ j) - 1).Prime →
      c * (2 ^ i * 53 ^ j) - 1 = k ∨ c * R - 1 ≤ c * (2 ^ i * 53 ^ j) - 1) :
    p = k ∨ c * R - 1 ≤ p := by
  rcases kept_parent_form (z := 53) hc hc2 hd hsq hodd hl with ⟨i, j, hij⟩ | hfar
  · have he : p = c * (2 ^ i * 53 ^ j) - 1 := by omega
    rw [he]
    exact hforms i j (he ▸ hp)
  · right
    omega

private theorem forms103 : ∀ i j : ℕ, (103 * (2 ^ i * 53 ^ j) - 1).Prime →
    103 * (2 ^ i * 53 ^ j) - 1 = 823 ∨ 13183 ≤ 103 * (2 ^ i * 53 ^ j) - 1 := by
  apply pure_cases (c := 103) (R := 128) (I := 7) (J := 2) (by decide) (by decide)
  intro i j hi hj hp
  interval_cases i <;> interval_cases j <;>
    first | (left; decide) | (right; decide) | norm_num at hp

private theorem forms211 : ∀ i j : ℕ, (211 * (2 ^ i * 53 ^ j) - 1).Prime →
    211 * (2 ^ i * 53 ^ j) - 1 = 421 ∨ 54015 ≤ 211 * (2 ^ i * 53 ^ j) - 1 := by
  apply pure_cases (c := 211) (R := 256) (I := 8) (J := 2) (by decide) (by decide)
  intro i j hi hj hp
  interval_cases i <;> interval_cases j <;>
    first | (left; decide) | (right; decide) | norm_num at hp

private theorem forms3391 : ∀ i j : ℕ, (3391 * (2 ^ i * 53 ^ j) - 1).Prime →
    3391 * (2 ^ i * 53 ^ j) - 1 = 6781 ∨ 27127 ≤ 3391 * (2 ^ i * 53 ^ j) - 1 := by
  apply pure_cases (c := 3391) (R := 8) (I := 3) (J := 1) (by decide) (by decide)
  intro i j hi hj hp
  interval_cases i <;> interval_cases j <;> first | (left; decide) | norm_num at hp

private theorem lower6781 {p : ℕ} (hp : p.Prime) (hd : 6781 ∣ p + 1) : 54247 ≤ p := by
  by_contra! hn
  obtain ⟨k, hk⟩ := hd
  have hk1 : 1 ≤ k := by omega
  have hk7 : k ≤ 7 := by omega
  obtain rfl : p = 6781 * k - 1 := by omega
  interval_cases k <;> norm_num at hp

private theorem lower13567 {p : ℕ} (hp : p.Prime) (hd : 13567 ∣ p + 1) : 54267 ≤ p := by
  by_contra! hn
  obtain ⟨k, hk⟩ := hd
  have hk1 : 1 ≤ k := by omega
  have hk3 : k ≤ 3 := by omega
  obtain rfl : p = 13567 * k - 1 := by omega
  interval_cases k <;> norm_num at hp

open OMA.Erdos1052Z79 (zleaves_except_set)

private theorem leaves53 {P L : Finset ℕ}
    (hL : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53)
    (hβ : ∀ x ∈ L, 1 ≤ weight P x ∧ weight P x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight P x ≤
      (weight P 211 * b3391 * b13567) * leafTail := by
  classical
  let Q := L.filter (fun x => 53 ∣ x + 1)
  let T : Finset ℕ := {211, 3391, 13567}
  let R := Q.filter (fun x => x ∉ T)
  have hfirst : ∀ k : ℕ, 1 ≤ k → k ≤ 12 → (2 ^ k * 53 - 1).Prime → 2 ^ k * 53 - 1 ∈ T := by
    intro k hk hk12 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hsecond : ∀ k : ℕ, 1 ≤ k → k ≤ 8 → (2 ^ k * 53 ^ 2 - 1).Prime → 2 ^ k * 53 ^ 2 - 1 ∈ T := by
    intro k hk hk8 hp
    interval_cases k <;> norm_num at hp
  have htail : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ leafTail := by
    have h := zleaves_except_set (z := 53) (s := 12) (s2 := 8) (excluded := T) (by norm_num)
      (by decide) hfirst hsecond hL hf
    norm_num [leafTail] at h ⊢
    exact h
  have hQ : Q ⊆ T ∪ R := by
    intro x hx
    by_cases ht : x ∈ T
    · exact Finset.mem_union_left _ ht
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, ht⟩)
  have hR {x : ℕ} (hx : x ∈ R) : x ∈ L :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have h211 : 1 ≤ weight P 211 := by
    by_cases hh : 211 ∈ P <;> norm_num [weight, b211, hh]
  have hT : ∀ x ∈ T, 1 ≤ weight P x := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h211
    · norm_num [weight, b3391, b6781]
    · norm_num [weight, b13567]
  have hQheight : ∏ x ∈ Q, weight P x ≤ (∏ x ∈ T, weight P x) * ∏ x ∈ R, weight P x := by
    have hD : Disjoint T R := Finset.disjoint_left.mpr (fun x hx hr => (Finset.mem_filter.mp hr).2 hx)
    rw [← Finset.prod_union hD]
    exact Finset.prod_le_prod_of_subset_of_one_le hQ
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => (Finset.mem_union.mp hx).elim (hT x) (fun hr => (hβ x (hR hr)).1))
  have htW : ∏ x ∈ T, weight P x = weight P 211 * b3391 * b13567 := by
    dsimp only [T]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hx : weight P 3391 = b3391 := by norm_num [weight]
    have hy : weight P 13567 = b13567 := by norm_num [weight]
    rw [hx, hy, mul_assoc]
  have hnonneg : 0 ≤ weight P 211 * b3391 * b13567 :=
    mul_nonneg (mul_nonneg (zero_le_one.trans h211) (by norm_num [b3391, b6781]))
      (by norm_num [b13567])
  rw [htW] at hQheight
  refine hQheight.trans (mul_le_mul_of_nonneg_left ?_ hnonneg)
  exact (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hR hx)).1)
    (fun x hx => (hβ x (hR hx)).2)).trans htail

/-- For the repeated prime 53, a simple divisor 103 forces the H2 2-exponent below 22. -/
theorem excludes_large_balance_z53_of_103 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h103P : 103 ∈ P) : False := by
  classical
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({53} : Finset ℕ) := fun c hc hcz =>
    hzP (Finset.mem_singleton.mp hcz ▸ hc)
  have h13P : 13 ∈ P := F1 13 (by decide) (by decide) (by decide) 103 h103P (by decide)
  have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3P h5P h7P h13P h31
  have hn127 : 127 ∉ P := fun h127 => kill_7_13_103_127 hP hz E h3P h5P h7P h13P h103P h127
  have hn421 : 421 ∉ P := by
    intro h421
    have h211 := F1 211 (by norm_num) (by decide) (by decide) 421 h421 (by decide)
    have hS : ({3, 5, 7, 13, 103, 211, 421} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact lower_kill hP hz E hS (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  have hn211 : 823 ∈ P → 211 ∉ P := by
    intro h823 h211
    have hS : ({3, 5, 7, 13, 103, 211, 823} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact lower_kill hP hz E hS (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight P p ∧
      weight P p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le hp
      (fun heq => hn31 (heq ▸ hp)) (fun heq => hn127 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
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
      rcases nx7 (z := 53) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7]
      · refine far_step (c := 7) (N := 181) (by decide) hfar hwp ?_
        by_cases h823 : 823 ∈ P <;> norm_num [weight, b7, b13, b103, h823]
    by_cases h13 : c = 13
    · subst c
      rcases nx13 (z := 53) (by decide) hpp hd
        (F6 13 (by decide) (by decide) (hcz 13 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b13]
      · refine far_step (c := 13) (N := 883) (by decide) hfar hwp ?_
        by_cases h823 : 823 ∈ P <;> norm_num [weight, b13, b103, h823]
    by_cases h103 : c = 103
    · subst c
      rcases parent_cases (R := 128) hpp hodd (by norm_num) (by decide) hd
          (F6 103 (by decide) (by decide) (hcz 103 hc) p hp) hl (by decide) forms103 with rfl | hfar
      · norm_num [weight, b103, hp]
      · refine far_step (c := 103) (N := 13183) (by decide) hfar hwp ?_
        by_cases h823 : 823 ∈ P <;> norm_num [weight, b103, h823]
    by_cases h211 : c = 211
    · subst c
      rcases parent_cases (R := 256) hpp hodd (by norm_num) (by decide) hd
          (F6 211 (by norm_num) (by decide) (hcz 211 hc) p hp) hl (by decide) forms211 with rfl | hfar
      · exact (hn421 hp).elim
      · exact far_step (c := 211) (N := 54015) (by decide) hfar hwp (by norm_num [weight, b211, hc])
    by_cases h3391 : c = 3391
    · subst c
      rcases parent_cases (R := 8) hpp hodd (by norm_num) (by decide) hd
          (F6 3391 (by norm_num) (by decide) (hcz 3391 hc) p hp) hl (by decide) forms3391 with rfl | hfar
      · norm_num [weight, b3391]
      · exact far_step (c := 3391) (N := 27127) (by decide) hfar hwp (by norm_num [weight, b3391, b6781])
    by_cases h6781 : c = 6781
    · subst c
      exact far_step (c := 6781) (N := 54247) (by decide) (lower6781 hpp hd) hwp
        (by norm_num [weight, b6781])
    by_cases h13567 : c = 13567
    · subst c
      exact far_step (c := 13567) (N := 54267) (by decide) (lower13567 hpp hd) hwp
        (by norm_num [weight, b13567])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h127 : c ≠ 127 := fun heq => hn127 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h103, h31, h127, h211, h3391, h6781, h13567])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight P) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight P x ∧
      weight P x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight P 3 * weight P 7 * weight P 31 * weight P 127) * ((8192 / 8190) * (32768 / 32767))
  let D := (weight P 211 * b3391 * b13567) * leafTail
  have h7one : 1 ≤ weight P 7 := by
    by_cases h823 : 823 ∈ P <;> norm_num [weight, b7, b13, b103, h823]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weight P x ≤ C := by
    apply mersenne_bound_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · exact ⟨by norm_num [weight], h7one, by norm_num [weight], by norm_num [weight]⟩
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight P x ≤ D := leaves53 hL hf hβ
  have hC0 : 0 ≤ C := by
    by_cases h823 : 823 ∈ P <;> norm_num [C, weight, b7, b13, b103, h823]
  have hD0 : 0 ≤ D := by
    by_cases h211 : 211 ∈ P <;> norm_num [D, weight, b211, b3391, b6781, b13567, leafTail, h211]
  have hX : ∏ x ∈ L, weight P x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 3 : ℕ) : ℚ) / ((53 ^ 3 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    by_cases h823 : 823 ∈ P
    · norm_num [C, D, weight, b7, b13, b103, b3391, b6781, b13567, leafTail, h823, hn211 h823]
    · by_cases h211 : 211 ∈ P <;>
        norm_num [C, D, weight, b7, b13, b103, b211, b3391, b6781, b13567, leafTail, h823, h211]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- With repeated prime 53, any H2 number with 2-exponent above 21
is divisible by 127 and has no factor 103. -/
theorem divisor_127_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) : 127 ∣ n ∧ ¬ 103 ∣ n := by
  rcases OMA.Erdos1052H2Frontier.simple_choices_of_large_h2 h (Or.inr (Or.inr rfl)) hS he h4 ha with
    ⟨h103, _⟩ | ht
  · exfalso
    have hz : Nat.Prime 53 := by norm_num
    obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
    have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
    obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
    rw [Nat.factorization_def n Nat.prime_two] at E
    have he2 : 2 ≤ n.factorization 53 :=
      (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
    have hzP : 53 ∉ P := fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 53)
    have h103P : 103 ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h103, h.2.ne'⟩⟩,
        by decide⟩
    exact excludes_large_balance_z53_of_103 hP hzP E h4 (by omega) (by omega) h103P
  · exact ht

end OMA.Erdos1052Z53

namespace OMA.Erdos1052Z23No733

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 lower_kill kill_7_13_31 kill_7_13_103_127 nx7 nx13 far_step
    kept_parent_form table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)

private def b823 : ℚ := (824 / 823) * (105344 / 105342)
private def b103 : ℚ := (104 / 103) * b823
private def b13 : ℚ := (14 / 13) * b103
private def b7 : ℚ := (8 / 7) * b13
private def b367 : ℚ := (368 / 367) * (11744 / 11742)
private def b1471 : ℚ := (1472 / 1471) * (1506304 / 1506302)

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 13 then b13 else if p = 103 then b103 else if p = 31 ∨ p = 127 then 1 else
    if p = 367 then b367 else if p = 823 then b823 else if p = 1471 then b1471 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) (h127 : p ≠ 127) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, b7, b13, b103, b823]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, b13, b103, b823]
  by_cases h103 : p = 103
  · subst p; norm_num [weight, b103, b823]
  by_cases h367 : p = 367
  · subst p; norm_num [weight, b367]
  by_cases h823 : p = 823
  · subst p; norm_num [weight, b823]
  by_cases h1471 : p = 1471
  · subst p; norm_num [weight, b1471]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h103,
    h31, h127, or_self, if_false, if_neg h367, if_neg h823, if_neg h1471]
  exact ⟨one_add_le_B hp, le_rfl⟩

open OMA.Erdos1052Z23 (kept_parent_cases parent_forms forms367 tail exceptions tail_bound)

private def initialLeafWeight : ℚ :=
  b367 * (b1471 * ((94208 / 94206) * ((4232 / 4230) * ((16928 / 16926) * (194672 / 194670)))))

private def leafBound : ℚ := initialLeafWeight * tail

private theorem leaves23 {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23)
    (hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight x ≤ leafBound := by
  classical
  let Q := L.filter (fun x => 23 ∣ x + 1)
  let R := Q.filter (fun x => x ∉ exceptions)
  have hRsub : R ⊆ L := fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have htail := tail_bound (fun x hx => (hLp x (hRsub hx)).1)
    (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun x hx => by
      have hxL := hRsub hx
      have hz := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 23)
        (by omega) (hleaf x hxL)
      refine ⟨k, j, ?_, ?_, he⟩
      · by_contra! hk
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at he
        have ho := (hLp x hxL).1.eq_two_or_odd.resolve_left (hLp x hxL).2
        have hzo : (23 ^ j : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
        omega
      · by_contra! hj
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero, mul_one] at he
        rw [he] at hz
        have hprim : Nat.Prime 23 := by norm_num
        have hh := (Nat.prime_dvd_prime_iff_eq hprim Nat.prime_two).mp (hprim.dvd_of_dvd_pow hz)
        omega)
  have hsub : Q ⊆ exceptions ∪ R := by
    intro x hx
    by_cases hm : x ∈ exceptions
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hm⟩)
  have hdis : Disjoint exceptions R := Finset.disjoint_left.mpr (fun x hx hxR =>
    (Finset.mem_filter.mp hxR).2 hx)
  have hK : ∏ x ∈ exceptions, weight x = initialLeafWeight := by
    unfold exceptions
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [initialLeafWeight, weight]
  have hleft : ∏ x ∈ Q, weight x ≤ initialLeafWeight * ∏ x ∈ R, weight x := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := weight) hsub
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => by
        rcases Finset.mem_union.mp hx with hxE | hxR
        · simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hxE
          rcases hxE with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight, b367, b1471]
        · exact (hβ x (hRsub hxR)).1)
    rwa [Finset.prod_union hdis, hK] at h
  have hright : ∏ x ∈ R, weight x ≤ ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hRsub hx)).1)
      (fun x hx => (hβ x (hRsub hx)).2)
  exact hleft.trans (mul_le_mul_of_nonneg_left (hright.trans htail) (by norm_num [initialLeafWeight, b367, b1471]))

private theorem forms103 : ∀ i j : ℕ, (103 * (2 ^ i * 23 ^ j) - 1).Prime →
    103 * (2 ^ i * 23 ^ j) - 1 ∈ ({823} : Finset ℕ) ∨
      13183 ≤ 103 * (2 ^ i * 23 ^ j) - 1 := by
  apply parent_forms (i0 := 7) (i1 := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem forms823 : ∀ i j : ℕ, (823 * (2 ^ i * 23 ^ j) - 1).Prime →
    823 * (2 ^ i * 23 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨ 105343 ≤ 823 * (2 ^ i * 23 ^ j) - 1 := by
  apply parent_forms (i0 := 7) (i1 := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem forms1471 : ∀ i j : ℕ, (1471 * (2 ^ i * 23 ^ j) - 1).Prime →
    1471 * (2 ^ i * 23 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨ 1506303 ≤ 1471 * (2 ^ i * 23 ^ j) - 1 := by
  apply parent_forms (i0 := 10) (i1 := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

/-- For the repeated prime 23, a simple divisor 103 and absence of 733 force the 2-exponent below 22. -/
theorem excludes_large_balance_without_733 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 23 ∉ P)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h103P : 103 ∈ P) (hn733 : 733 ∉ P) : False := by
  classical
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({23} : Finset ℕ) := fun c hc hcz =>
    hzP (Finset.mem_singleton.mp hcz ▸ hc)
  have h13P : 13 ∈ P := F1 13 (by decide) (by decide) (by decide) 103 h103P (by decide)
  have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3P h5P h7P h13P h31
  have hn127 : 127 ∉ P := fun h127 => kill_7_13_103_127 hP hz E h3P h5P h7P h13P h103P h127
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le
      (fun heq => hn31 (heq ▸ hp)) (fun heq => hn127 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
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
      rcases nx7 (z := 23) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp
          (by norm_num [weight, b7, b13, b103, b823])
    by_cases h13 : c = 13
    · subst c
      rcases nx13 (z := 23) (by decide) hpp hd
        (F6 13 (by decide) (by decide) (hcz 13 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b13]
      · exact far_step (c := 13) (N := 883) (by decide) hfar hwp
          (by norm_num [weight, b13, b103, b823])
    by_cases h103 : c = 103
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 103 (by norm_num) (by decide) (hcz 103 hc) p hp) hl (by decide)
          forms103 with hnear | hfar
      · have h : p = 823 := Finset.mem_singleton.mp hnear
        subst p
        norm_num [weight, b103]
      · exact far_step (c := 103) (N := 13183) (by decide) hfar hwp
          (by norm_num [weight, b103, b823])
    by_cases h367 : c = 367
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 367 (by norm_num) (by decide) (hcz 367 hc) p hp) hl (by decide)
          forms367 with hnear | hfar
      · have h : p = 733 := Finset.mem_singleton.mp hnear
        subst p
        exact (hn733 hp).elim
      · exact far_step (c := 367) (N := 11743) (by decide) hfar hwp (by norm_num [weight, b367])
    by_cases h823 : c = 823
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 823 (by norm_num) (by decide) (hcz 823 hc) p hp) hl (by decide)
          forms823 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 823) (N := 105343) (by decide) hfar hwp (by norm_num [weight, b823])
    by_cases h1471 : c = 1471
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 1471 (by norm_num) (by decide) (hcz 1471 hc) p hp) hl (by decide)
          forms1471 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 1471) (N := 1506303) (by decide) hfar hwp (by norm_num [weight, b1471])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h127 : c ≠ 127 := fun heq => hn127 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h103, h31, h127, h367, h823, h1471])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight 3 * weight 7 * weight 31 * weight 127) * ((8192 / 8190) * (32768 / 32767))
  have hM : ∏ x ∈ L.filter (fun x => ¬ 23 ∣ x + 1), weight x ≤ C := by
    apply mersenne_bound_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · norm_num [weight, b7, b13, b103, b823]
  have hZ : ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight x ≤ leafBound := leaves23 hL hf hβ
  have hC0 : 0 ≤ C := by norm_num [C, weight, b7, b13, b103, b823]
  have hX : ∏ x ∈ L, weight x ≤ C * leafBound := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 23 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 23 ^ 3 : ℕ) : ℚ) / ((23 ^ 3 : ℕ) : ℚ)) *
      (C * leafBound) < 2 := by norm_num [C, weight, b7, b13, b103, b823, leafBound,
        initialLeafWeight, tail, b367, b1471]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (23 : ℕ)) (le_refl 23) he)
    hC0 (by norm_num [leafBound, initialLeafWeight, tail, b367, b1471]) (le_refl leafBound) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- If the repeated odd prime is 23 and H2 has 2-exponent greater than 21,
then both 733 and 367 must divide the number. -/
theorem divisors_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) : 733 ∣ n ∧ 367 ∣ n := by
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have hzP : 23 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 23)
  have memP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hp23 : p ≠ 23) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun ht => hp23 (Finset.mem_singleton.mp ht)⟩
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have h103 := (OMA.Erdos1052Z23.h2_z23_large_requires_103 h hS he h4 ha).1
  have h103P := memP 103 (by norm_num) (by decide) (by decide) h103
  have he2 : 2 ≤ n.factorization 23 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 23).mpr rfl).2.2
  have h733 : 733 ∈ P := by
    by_contra hn733
    exact excludes_large_balance_without_733 hP hzP E h4 (by omega) (by omega) h103P hn733
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ n.factorization 23 → c ∈ ({23} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  exact ⟨dvd_of_mem 733 h733, dvd_of_mem 367 (F1 367 (by norm_num) (by decide) (by decide) 733 h733 (by decide))⟩

end OMA.Erdos1052Z23No733

namespace OMA.Erdos1052Z23No733

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z83 (lower_prod_cutoff)

/-- Known simple divisors in the remaining z = 23 case of H2. -/
def requiredSimplePrimes : Finset ℕ := {3, 5, 7, 13, 103, 367, 733}

/-- Quantitative cutoffs for any extra simple prime in the remaining z = 23 cases. -/
theorem additional_simple_prime_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (h103 : 103 ∈ P) (h733 : 733 ∈ P) :
    (∀ p ∈ P, p ∉ requiredSimplePrimes → 569 ≤ p) ∧
    (823 ∈ P → ∀ p ∈ P, p ∉ insert 823 requiredSimplePrimes → 1840 ≤ p) ∧
    (1471 ∈ P → ∀ p ∈ P, p ∉ insert 1471 requiredSimplePrimes → 927 ≤ p) := by
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have h13 := F1 13 (by decide) (by decide) (by decide) 103 h103 (by decide)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h367 := F1 367 (by norm_num) (by decide) (by decide) 733 h733 (by decide)
  have hS : requiredSimplePrimes ⊆ P := by
    intro p hp
    simp only [requiredSimplePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨?_, ?_, ?_⟩
  · have hc : (2 : ℚ) ≤ (1 + 1 / (568 : ℚ)) *
        ∏ p ∈ requiredSimplePrimes, (1 + 1 / (p : ℚ)) := by
      norm_num [requiredSimplePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn => Nat.succ_le_of_lt (lower_prod_cutoff hP hz E hS hc p hp hn)
  · intro h823
    have hc : (2 : ℚ) ≤ (1 + 1 / (1839 : ℚ)) *
        ∏ p ∈ insert 823 requiredSimplePrimes, (1 + 1 / (p : ℚ)) := by
      norm_num [requiredSimplePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn => Nat.succ_le_of_lt
      (lower_prod_cutoff hP hz E (Finset.insert_subset h823 hS) hc p hp hn)
  · intro h1471
    have hc : (2 : ℚ) ≤ (1 + 1 / (926 : ℚ)) *
        ∏ p ∈ insert 1471 requiredSimplePrimes, (1 + 1 / (p : ℚ)) := by
      norm_num [requiredSimplePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn => Nat.succ_le_of_lt
      (lower_prod_cutoff hP hz E (Finset.insert_subset h1471 hS) hc p hp hn)

end OMA.Erdos1052Z23No733

namespace OMA.Erdos1052Z23ParentOptions

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 lower_kill kill_7_13_31 kill_7_13_103_127 nx7 nx13 far_step
    kept_parent_form far_of_small table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)

private def b733 : ℚ := (734 / 733) * (23456 / 23454)
private def b103 : ℚ := (104 / 103) * (13184 / 13182)
private def b13 : ℚ := (14 / 13) * b103
private def b7 : ℚ := (8 / 7) * b13
private def b367 : ℚ := (368 / 367) * b733
private def b1471 : ℚ := 1

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 13 then b13 else if p = 103 then b103 else if p = 31 ∨ p = 127 then 1 else
    if p = 367 then b367 else if p = 733 then b733 else if p = 1471 then b1471 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) (h127 : p ≠ 127)
    (h1471 : p ≠ 1471) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, b7, b13, b103]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, b13, b103]
  by_cases h103 : p = 103
  · subst p; norm_num [weight, b103]
  by_cases h367 : p = 367
  · subst p; norm_num [weight, b367, b733]
  by_cases h733 : p = 733
  · subst p; norm_num [weight, b733]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h103,
    h31, h127, or_self, if_false, if_neg h367, if_neg h733, if_neg h1471]
  exact ⟨one_add_le_B hp, le_rfl⟩

open OMA.Erdos1052Z23 (kept_parent_cases parent_forms forms367 forms733 tail exceptions tail_bound)
open OMA.Erdos1052Z23No733 (forms103)

private def initialLeafWeight : ℚ :=
  b367 * (b1471 * ((94208 / 94206) * ((4232 / 4230) * ((16928 / 16926) * (194672 / 194670)))))

private def leafBound : ℚ := initialLeafWeight * tail

private theorem leaves23 {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23)
    (hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight x ≤ leafBound := by
  classical
  let Q := L.filter (fun x => 23 ∣ x + 1)
  let R := Q.filter (fun x => x ∉ exceptions)
  have hRsub : R ⊆ L := fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have htail := tail_bound (fun x hx => (hLp x (hRsub hx)).1)
    (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun x hx => by
      have hxL := hRsub hx
      have hz := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 23)
        (by omega) (hleaf x hxL)
      refine ⟨k, j, ?_, ?_, he⟩
      · by_contra! hk
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at he
        have ho := (hLp x hxL).1.eq_two_or_odd.resolve_left (hLp x hxL).2
        have hzo : (23 ^ j : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
        omega
      · by_contra! hj
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero, mul_one] at he
        rw [he] at hz
        have hprim : Nat.Prime 23 := by norm_num
        have hh := (Nat.prime_dvd_prime_iff_eq hprim Nat.prime_two).mp (hprim.dvd_of_dvd_pow hz)
        omega)
  have hsub : Q ⊆ exceptions ∪ R := by
    intro x hx
    by_cases hm : x ∈ exceptions
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hm⟩)
  have hdis : Disjoint exceptions R := Finset.disjoint_left.mpr (fun x hx hxR =>
    (Finset.mem_filter.mp hxR).2 hx)
  have hK : ∏ x ∈ exceptions, weight x = initialLeafWeight := by
    unfold exceptions
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [initialLeafWeight, weight]
  have hleft : ∏ x ∈ Q, weight x ≤ initialLeafWeight * ∏ x ∈ R, weight x := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := weight) hsub
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => by
        rcases Finset.mem_union.mp hx with hxE | hxR
        · simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hxE
          rcases hxE with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight, b367, b1471, b733]
        · exact (hβ x (hRsub hxR)).1)
    rwa [Finset.prod_union hdis, hK] at h
  have hright : ∏ x ∈ R, weight x ≤ ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hRsub hx)).1)
      (fun x hx => (hβ x (hRsub hx)).2)
  exact hleft.trans (mul_le_mul_of_nonneg_left (hright.trans htail) (by norm_num [initialLeafWeight, b367, b1471, b733]))

/-- For repeated prime 23, the H2 balance at 2-exponent at least 22 requires 823 or 1471. -/
theorem excludes_large_balance_without_823_and_1471 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 23 ∉ P)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h103P : 103 ∈ P) (hn823 : 823 ∉ P) (hn1471 : 1471 ∉ P) : False := by
  classical
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({23} : Finset ℕ) := fun c hc hcz =>
    hzP (Finset.mem_singleton.mp hcz ▸ hc)
  have h13P : 13 ∈ P := F1 13 (by decide) (by decide) (by decide) 103 h103P (by decide)
  have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3P h5P h7P h13P h31
  have hn127 : 127 ∉ P := fun h127 => kill_7_13_103_127 hP hz E h3P h5P h7P h13P h103P h127
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le
      (fun heq => hn31 (heq ▸ hp)) (fun heq => hn127 (heq ▸ hp)) (fun heq => hn1471 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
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
      rcases nx7 (z := 23) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp
          (by norm_num [weight, b7, b13, b103])
    by_cases h13 : c = 13
    · subst c
      rcases nx13 (z := 23) (by decide) hpp hd
        (F6 13 (by decide) (by decide) (hcz 13 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b13]
      · exact far_step (c := 13) (N := 883) (by decide) hfar hwp
          (by norm_num [weight, b13, b103])
    by_cases h103 : c = 103
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 103 (by norm_num) (by decide) (hcz 103 hc) p hp) hl (by decide)
          forms103 with hnear | hfar
      · have h : p = 823 := Finset.mem_singleton.mp hnear
        subst p
        exact (hn823 hp).elim
      · exact far_step (c := 103) (N := 13183) (by decide) hfar hwp
          (by norm_num [weight, b103])
    by_cases h367 : c = 367
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 367 (by norm_num) (by decide) (hcz 367 hc) p hp) hl (by decide)
          forms367 with hnear | hfar
      · have h : p = 733 := Finset.mem_singleton.mp hnear
        subst p
        norm_num [weight, b367]
      · exact far_step (c := 367) (N := 11743) (by decide) hfar hwp (by norm_num [weight, b367, b733])
    by_cases h733 : c = 733
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 733 (by norm_num) (by decide) (hcz 733 hc) p hp) hl (by decide)
          forms733 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 733) (N := 23455) (by decide) hfar hwp (by norm_num [weight, b733])
    have h1471 : c ≠ 1471 := fun heq => hn1471 (heq ▸ hc)
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h127 : c ≠ 127 := fun heq => hn127 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h103, h31, h127, h367, h733, h1471])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight 3 * weight 7 * weight 31 * weight 127) * ((8192 / 8190) * (32768 / 32767))
  have hM : ∏ x ∈ L.filter (fun x => ¬ 23 ∣ x + 1), weight x ≤ C := by
    apply mersenne_bound_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · norm_num [weight, b7, b13, b103]
  have hZ : ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight x ≤ leafBound := leaves23 hL hf hβ
  have hC0 : 0 ≤ C := by norm_num [C, weight, b7, b13, b103]
  have hX : ∏ x ∈ L, weight x ≤ C * leafBound := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 23 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 23 ^ 3 : ℕ) : ℚ) / ((23 ^ 3 : ℕ) : ℚ)) *
      (C * leafBound) < 2 := by norm_num [C, weight, b7, b13, b103, leafBound,
        initialLeafWeight, tail, b367, b1471, b733]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (23 : ℕ)) (le_refl 23) he)
    hC0 (by norm_num [leafBound, initialLeafWeight, tail, b367, b1471, b733]) (le_refl leafBound) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- If the repeated odd prime is 23 and H2 has 2-exponent greater than 21,
then either 823 or 1471 divides the number. -/
theorem parent_choices_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) : 823 ∣ n ∨ 1471 ∣ n := by
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have hzP : 23 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 23)
  have memP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hp23 : p ≠ 23) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun ht => hp23 (Finset.mem_singleton.mp ht)⟩
  have h103 := (OMA.Erdos1052Z23.h2_z23_large_requires_103 h hS he h4 ha).1
  have h103P := memP 103 (by norm_num) (by decide) (by decide) h103
  have he2 : 2 ≤ n.factorization 23 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 23).mpr rfl).2.2
  by_contra! hd
  exact excludes_large_balance_without_823_and_1471 hP hzP E h4 (by omega) (by omega) h103P
    (fun hmem => hd.1 ((Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).1)).2.1))
    (fun hmem => hd.2 ((Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).1)).2.1))

end OMA.Erdos1052Z23ParentOptions

namespace OMA.Erdos1052Z41Further

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 nx7 nx13 nx127 far_step
    zleaves_except2 table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)

private def b127 : ℚ := (128 / 127) * (4064 / 4062)
private def b13 : ℚ := (14 / 13) * (884 / 882)
private def b7 : ℚ := (8 / 7) * b13
private def leafCap : ℚ := (68921 / 68918) * ((1681 / 1679) * (20992 / 20990))

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 13 then b13 else if p = 127 then b127 else if p = 31 then 1 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, b7, b13, b127]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, b13, b127]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h127, if_neg h31]
  exact ⟨one_add_le_B hp, le_rfl⟩

/-- With repeated prime 41, the residual H2 branch requires the simple divisor 163. -/
theorem excludes_large_balance_z41_without_163 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (hn103 : 103 ∉ P) (hn163 : 163 ∉ P) : False := by
  classical
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({41} : Finset ℕ) := fun c hc hcz =>
    hzP (Finset.mem_singleton.mp hcz ▸ hc)
  have h13P : 13 ∈ P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm he
  have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3P h5P h7P h13P h31
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le
      (fun heq => hn31 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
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
      rcases nx7 (z := 41) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp (by norm_num [weight, b7, b13, b127])
    by_cases h13 : c = 13
    · subst c
      rcases nx13 (z := 41) (by decide) hpp hd
        (F6 13 (by decide) (by decide) (hcz 13 hc) p hp) hl with rfl | hfar
      · exact (hn103 hp).elim
      · exact far_step (c := 13) (N := 883) (by decide) hfar hwp (by norm_num [weight, b13])
    by_cases h127 : c = 127
    · subst c
      exact far_step (c := 127) (N := 4063) (by decide)
        (nx127 (z := 41) (by decide) hpp hd hl) hwp (by norm_num [weight, b127])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h127, h31])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight 3 * weight 7 * weight 31 * weight 127) * ((8192 / 8190) * (32768 / 32767))
  have hM : ∏ x ∈ L.filter (fun x => ¬ 41 ∣ x + 1), weight x ≤ C := by
    apply mersenne_bound_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · norm_num [weight, b7, b13, b127]
  have hZ : ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight x ≤ leafCap := by
    refine (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx => (hβ x (Finset.mem_filter.mp hx).1).2)).trans ?_
    have hsmall {k : ℕ} (hk : 1 ≤ k) (hk9 : k ≤ 9) (hp : (2 ^ k * 41 - 1).Prime) :
        2 ^ k * 41 - 1 = 163 := by
      interval_cases k <;> first | decide | norm_num at hp
    have h := zleaves_except2 (z := 41) (s := 9) (s2 := 0) (q0 := 163) hz (by decide)
        (fun _ => hsmall) (by omega) hL hf
    have hEq : (L.filter (fun x => 41 ∣ x + 1)).filter (fun x => ¬ x = 163) =
        L.filter (fun x => 41 ∣ x + 1) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · exact And.left
      rintro ⟨hp, hd⟩
      exact ⟨⟨hp, hd⟩, fun heq => hn163 (heq ▸ hLP hp)⟩
    rw [hEq] at h
    norm_num [leafCap] at h ⊢
    exact h
  have hC0 : 0 ≤ C := by norm_num [C, weight, b7, b13, b127]
  have hX : ∏ x ∈ L, weight x ≤ C * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 41 ^ 3 : ℕ) : ℚ) / ((41 ^ 3 : ℕ) : ℚ)) *
      (C * leafCap) < 2 := by norm_num [C, weight, b7, b13, b127, leafCap]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he)
    hC0 (by norm_num [leafCap]) (le_refl leafCap) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))


/-- A number in the large-exponent z = 41 branch has the simple divisor 163. -/
theorem divisor_163_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) : 163 ∣ n := by
  have hn103 := (OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 ha).2
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 41 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  have hzP : 41 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 41)
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  by_contra hn163
  exact excludes_large_balance_z41_without_163 hP hzP E h4 (by omega) (by omega)
    (fun h => hn103 (dvd_of_mem 103 h)) (fun h => hn163 (dvd_of_mem 163 h))

/-- The simple divisors forced by the remaining z = 41 branch. -/
def requiredSimplePrimes : Finset ℕ := {3, 5, 7, 13, 127, 163}

/-- The forced simple divisors imply that any additional simple divisor
is at least 647. Three possible further divisors strengthen this cutoff. -/
theorem additional_simple_prime_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) :
    (∀ p ∈ P, p ∉ requiredSimplePrimes → 647 ≤ p) ∧
    (1303 ∈ P → ∀ p ∈ P, p ∉ insert 1303 requiredSimplePrimes → 1286 ≤ p) ∧
    (1663 ∈ P → ∀ p ∈ P, p ∉ insert 1663 requiredSimplePrimes → 1060 ≤ p) ∧
    (3361 ∈ P → ∀ p ∈ P, p ∉ insert 3361 requiredSimplePrimes → 802 ≤ p) := by
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm he
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have hS : requiredSimplePrimes ⊆ P := by
    intro p hp
    simp only [requiredSimplePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : (2 : ℚ) ≤ (1 + 1 / (646 : ℚ)) *
        ∏ p ∈ requiredSimplePrimes, (1 + 1 / (p : ℚ)) := by
      norm_num [requiredSimplePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn =>
      Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hS hc p hp hn)
  · intro hq
    have hc : (2 : ℚ) ≤ (1 + 1 / (1285 : ℚ)) *
        ∏ p ∈ insert 1303 requiredSimplePrimes, (1 + 1 / (p : ℚ)) := by
      norm_num [requiredSimplePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn => Nat.succ_le_of_lt
      (OMA.Erdos1052Z83.lower_prod_cutoff hP hz E (Finset.insert_subset hq hS) hc p hp hn)
  · intro hq
    have hc : (2 : ℚ) ≤ (1 + 1 / (1059 : ℚ)) *
        ∏ p ∈ insert 1663 requiredSimplePrimes, (1 + 1 / (p : ℚ)) := by
      norm_num [requiredSimplePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn => Nat.succ_le_of_lt
      (OMA.Erdos1052Z83.lower_prod_cutoff hP hz E (Finset.insert_subset hq hS) hc p hp hn)
  · intro hq
    have hc : (2 : ℚ) ≤ (1 + 1 / (801 : ℚ)) *
        ∏ p ∈ insert 3361 requiredSimplePrimes, (1 + 1 / (p : ℚ)) := by
      norm_num [requiredSimplePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn => Nat.succ_le_of_lt
      (OMA.Erdos1052Z83.lower_prod_cutoff hP hz E (Finset.insert_subset hq hS) hc p hp hn)

end OMA.Erdos1052Z41Further

namespace OMA.Erdos1052Z53With421

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 nx7 nx13 nx127 far_step
    kept_parent_form table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)

private def b1663 : ℚ := (1664 / 1663) * (9978 / 9976)
private def b13 : ℚ := (14 / 13) * (2054 / 2052)
private def b7 : ℚ := (8 / 7) * b13
private def b127 : ℚ := (128 / 127) * (4064 / 4062)
private def b211 : ℚ := (212 / 211) * (54016 / 54014)
private def b3391 : ℚ := 3392 / 3390
private def b13567 : ℚ := 13568 / 13566
private def leafTail : ℚ := (148877 / 148874) * ((719104 / 719102) * (217088 / 217086))

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 13 then b13 else if p = 31 then 1 else if p = 127 then b127 else
    if p = 1663 then b1663 else if p = 211 then b211 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, b7, b13]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, b13]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127]
  by_cases h1663 : p = 1663
  · subst p; norm_num [weight, b1663]
  by_cases h211 : p = 211
  · subst p; norm_num [weight, b211]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h127, if_neg h1663, if_neg h211]
  exact ⟨one_add_le_B hp, le_rfl⟩

open OMA.Erdos1052H2Frontier (parent13 parent1663)
open OMA.Erdos1052Z53 (parent_cases forms211)
open OMA.Erdos1052Z79 (zleaves_except_set)

private theorem leaves53 {L : Finset ℕ}
    (hL : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53)
    (hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight x ≤
      (b211 * b3391 * b13567) * leafTail := by
  classical
  let Q := L.filter (fun x => 53 ∣ x + 1)
  let T : Finset ℕ := {211, 3391, 13567}
  let R := Q.filter (fun x => x ∉ T)
  have hfirst : ∀ k : ℕ, 1 ≤ k → k ≤ 12 → (2 ^ k * 53 - 1).Prime → 2 ^ k * 53 - 1 ∈ T := by
    intro k hk hk12 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hsecond : ∀ k : ℕ, 1 ≤ k → k ≤ 8 → (2 ^ k * 53 ^ 2 - 1).Prime → 2 ^ k * 53 ^ 2 - 1 ∈ T := by
    intro k hk hk8 hp
    interval_cases k <;> norm_num at hp
  have htail : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ leafTail := by
    have h := zleaves_except_set (z := 53) (s := 12) (s2 := 8) (excluded := T) (by norm_num)
      (by decide) hfirst hsecond hL hf
    norm_num [leafTail] at h ⊢
    exact h
  have hQ : Q ⊆ T ∪ R := by
    intro x hx
    by_cases ht : x ∈ T
    · exact Finset.mem_union_left _ ht
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, ht⟩)
  have hR {x : ℕ} (hx : x ∈ R) : x ∈ L :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have h211 : 1 ≤ weight 211 := by
    norm_num [weight, b211]
  have hT : ∀ x ∈ T, 1 ≤ weight x := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h211
    · norm_num [weight, b3391]
    · norm_num [weight, b13567]
  have hQheight : ∏ x ∈ Q, weight x ≤ (∏ x ∈ T, weight x) * ∏ x ∈ R, weight x := by
    have hD : Disjoint T R := Finset.disjoint_left.mpr (fun x hx hr => (Finset.mem_filter.mp hr).2 hx)
    rw [← Finset.prod_union hD]
    exact Finset.prod_le_prod_of_subset_of_one_le hQ
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => (Finset.mem_union.mp hx).elim (hT x) (fun hr => (hβ x (hR hr)).1))
  have htW : ∏ x ∈ T, weight x = weight 211 * b3391 * b13567 := by
    dsimp only [T]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have hx : weight 3391 = b3391 := by norm_num [weight, b3391]
    have hy : weight 13567 = b13567 := by norm_num [weight, b13567]
    rw [hx, hy, mul_assoc]
  have hnonneg : 0 ≤ weight 211 * b3391 * b13567 :=
    mul_nonneg (mul_nonneg (zero_le_one.trans h211) (by norm_num [b3391]))
      (by norm_num [b13567])
  rw [htW] at hQheight
  refine hQheight.trans (mul_le_mul_of_nonneg_left ?_ hnonneg)
  exact (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hR hx)).1)
    (fun x hx => (hβ x (hR hx)).2)).trans htail

/-- If the only repeated odd prime is 53 and 103 is absent, the balance
forces 421 to be simple whenever the 2-exponent is at least 22. -/
theorem excludes_large_balance_without_421 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h103 : 103 ∉ P) (hn421 : 421 ∉ P) : False := by
  classical
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({53} : Finset ℕ) := fun c hc hcz =>
    hzP (Finset.mem_singleton.mp hcz ▸ hc)
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he
  have h7P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3P h5P h7P h13P h31
  have hn17 : 17 ∉ P := fun h => by
    have hbad := h3src 17 h (by decide)
    omega
  have hn11 : 11 ∉ P := fun h => by
    have hbad := h3src 11 h (by decide)
    omega
  have hn43 : 43 ∉ P := fun h =>
    hn11 (F1 11 (by decide) (by decide) (by decide) 43 h (by decide))
  have hn67 : 67 ∉ P := fun h =>
    hn17 (F1 17 (by decide) (by decide) (by decide) 67 h (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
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
      rcases nx7 (z := 53) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp (by norm_num [weight, b7, b13])
    by_cases h13 : c = 13
    · subst c
      have hn3 : ¬ 3 ∣ p + 1 := by
        intro hd3
        have h5 := h3src p hp hd3
        subst p
        norm_num at hd
      have hd17 : ¬ 17 ∣ p + 1 := fun hd' =>
        hn17 (F1 17 (by decide) (by decide) (by decide) p hp hd')
      have hd43 : ¬ 43 ∣ p + 1 := fun hd' =>
        hn43 (F1 43 (by decide) (by decide) (by decide) p hp hd')
      have hd67 : ¬ 67 ∣ p + 1 := fun hd' =>
        hn67 (F1 67 (by decide) (by decide) (by decide) p hp hd')
      rcases parent13 (by decide) hpp hd (F6 13 (by decide) (by decide) (hcz 13 hc) p hp)
          hl hn3 (h5no p hp) hd17 hd43 hd67 with rfl | rfl | hfar
      · exact (h103 hp).elim
      · norm_num [weight, b1663, b13]
      · exact far_step (c := 13) (N := 2053) (by decide) hfar hwp (by norm_num [weight, b13])
    by_cases h1663 : c = 1663
    · subst c
      exact far_step (c := 1663) (N := 9977) (by decide) (parent1663 hpp hd) hwp
        (by norm_num [weight, b1663])
    by_cases h127 : c = 127
    · subst c
      exact far_step (c := 127) (N := 4063) (by decide) (nx127 (z := 53) (by decide) hpp hd hl) hwp
        (by norm_num [weight, b127])
    by_cases h211 : c = 211
    · subst c
      have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
      rcases parent_cases (R := 256) hpp hodd (by norm_num) (by decide) hd
          (F6 211 (by norm_num) (by decide) (hcz 211 hc) p hp) hl (by decide) forms211 with rfl | hfar
      · exact (hn421 hp).elim
      · exact far_step (c := 211) (N := 54015) (by decide) hfar hwp (by norm_num [weight, b211])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h127, h1663, h211])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight 3 * weight 7 * weight 31 * weight 127) * ((8192 / 8190) * (32768 / 32767))
  let D := (b211 * b3391 * b13567) * leafTail
  have h7one : 1 ≤ weight 7 := by
    norm_num [weight, b7, b13]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weight x ≤ C := by
    apply mersenne_bound_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · exact ⟨by norm_num [weight], h7one, by norm_num [weight], by norm_num [weight, b127]⟩
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight x ≤ D := leaves53 hL hf hβ
  have hC0 : 0 ≤ C := by
    norm_num [C, weight, b7, b13, b127]
  have hD0 : 0 ≤ D := by
    norm_num [D, b211, b3391, b13567, leafTail]
  have hX : ∏ x ∈ L, weight x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 3 : ℕ) : ℚ) / ((53 ^ 3 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    norm_num [C, D, weight, b7, b13, b127, b211, b3391, b13567, leafTail]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- If H2 has repeated odd prime 53 and a 2-exponent above 21, then both
421 and 211 divide the number. -/
theorem divisors_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) : 421 ∣ n ∧ 211 ∣ n := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 53)
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have hn103 := (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).2
  have hn103P : 103 ∉ P := fun hp => hn103 (dvd_of_mem 103 hp)
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have h421 : 421 ∈ P := by
    by_contra hn421
    exact excludes_large_balance_without_421 hP hzP E h4 (by omega) (by omega) hn103P hn421
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ n.factorization 53 → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  exact ⟨dvd_of_mem 421 h421, dvd_of_mem 211 (F1 211 (by norm_num) (by decide) (by decide) 421 h421 (by decide))⟩


open OMA.Erdos1052Z83 (lower_prod_cutoff)

/-- Known simple primes in the remaining case for repeated prime 53. -/
def requiredSimplePrimes : Finset ℕ := {3, 5, 7, 13, 127, 211, 421}

/-- The known simple primes bound the size of additional simple primes. -/
theorem additional_simple_prime_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (ha : 22 ≤ m) (he : 3 ≤ e) (h127 : 127 ∈ P) (h421 : 421 ∈ P) :
    (∀ p ∈ P, p ∉ requiredSimplePrimes → 1784 ≤ p) ∧
    (3391 ∈ P → ∀ p ∈ P, p ∉ insert 3391 requiredSimplePrimes → 3766 ≤ p) ∧
    (13567 ∈ P → ∀ p ∈ P, p ∉ insert 13567 requiredSimplePrimes → 2055 ≤ p) ∧
    (3391 ∈ P → 13567 ∈ P → ∀ p ∈ P,
      p ∉ insert 3391 (insert 13567 requiredSimplePrimes) → 5213 ≤ p) := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm ha he
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h211 := F1 211 (by norm_num) (by decide) (by decide) 421 h421 (by decide)
  have hS : requiredSimplePrimes ⊆ P := by
    intro p hp
    simp only [requiredSimplePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : (2 : ℚ) ≤ (1 + 1 / (1783 : ℚ)) *
        ∏ p ∈ requiredSimplePrimes, (1 + 1 / (p : ℚ)) := by
      norm_num [requiredSimplePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn => Nat.succ_le_of_lt (lower_prod_cutoff hP hz E hS hc p hp hn)
  · intro h3391
    have hc : (2 : ℚ) ≤ (1 + 1 / (3765 : ℚ)) *
        ∏ p ∈ insert 3391 requiredSimplePrimes, (1 + 1 / (p : ℚ)) := by
      norm_num [requiredSimplePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn => Nat.succ_le_of_lt
      (lower_prod_cutoff hP hz E (Finset.insert_subset h3391 hS) hc p hp hn)
  · intro h13567
    have hc : (2 : ℚ) ≤ (1 + 1 / (2054 : ℚ)) *
        ∏ p ∈ insert 13567 requiredSimplePrimes, (1 + 1 / (p : ℚ)) := by
      norm_num [requiredSimplePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn => Nat.succ_le_of_lt
      (lower_prod_cutoff hP hz E (Finset.insert_subset h13567 hS) hc p hp hn)
  · intro h3391 h13567
    have hc : (2 : ℚ) ≤ (1 + 1 / (5212 : ℚ)) *
        ∏ p ∈ insert 3391 (insert 13567 requiredSimplePrimes), (1 + 1 / (p : ℚ)) := by
      norm_num [requiredSimplePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn => Nat.succ_le_of_lt
      (lower_prod_cutoff hP hz E (Finset.insert_subset h3391 (Finset.insert_subset h13567 hS)) hc p hp hn)

end OMA.Erdos1052Z53With421

namespace OMA.Erdos1052Z41Without1303

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 nx7 nx13 nx127 far_step
    zleaves_except2 table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (kept_parent_form)

private def b1663 : ℚ := (1664 / 1663) * (212864 / 212862)
private def b13 : ℚ := (14 / 13) * b1663
private def b7 : ℚ := (8 / 7) * b13
private def b127 : ℚ := (128 / 127) * (32512 / 32510)
private def b163 : ℚ := (164 / 163) * (26732 / 26730)
private def b3361 : ℚ := (3362 / 3361) * (107552 / 107550)
private def leafTail : ℚ := (68921 / 68918) * ((1721344 / 1721342) * (167936 / 167934))
private def leafCap : ℚ := (b163 * b3361 * (41984 / 41982) * (53792 / 53790)) * leafTail

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
  if p = 13 then b13 else if p = 31 then 1 else if p = 127 then b127 else
  if p = 163 then b163 else if p = 1663 then b1663 else if p = 3361 then b3361 else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, b7, b13, b1663]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, b13, b1663]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127]
  by_cases h163 : p = 163
  · subst p; norm_num [weight, b163]
  by_cases h1663 : p = 1663
  · subst p; norm_num [weight, b1663]
  by_cases h3361 : p = 3361
  · subst p; norm_num [weight, b3361]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h127, if_neg h163, if_neg h1663, if_neg h3361]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem kept_parent_cases {p c N : ℕ} {near : Finset ℕ}
    (hp : p.Prime) (hodd : p % 2 = 1) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hl : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({41} : Finset ℕ) → t ∣ p + 1 → c ≤ t)
    (hN : N + 1 ≤ 2 * c * (c + 1))
    (hforms : ∀ i j : ℕ, (c * (2 ^ i * 41 ^ j) - 1).Prime →
      c * (2 ^ i * 41 ^ j) - 1 ∈ near ∨ N ≤ c * (2 ^ i * 41 ^ j) - 1) :
    p ∈ near ∨ N ≤ p := by
  rcases kept_parent_form (z := 41) hc hc2 hd hsq hodd hl with ⟨i, j, hij⟩ | hbig
  · have he : p = c * (2 ^ i * 41 ^ j) - 1 := by omega
    rw [he]
    exact hforms i j (he ▸ hp)
  · exact Or.inr (by omega)

private theorem parent_forms {c N i0 i1 : ℕ} {near : Finset ℕ}
    (hc : 3 ≤ c) (hcodd : c % 2 = 1)
    (hN0 : N + 1 ≤ c * 2 ^ i0) (hN1 : N + 1 ≤ c * (2 ^ i1 * 41))
    (hN2 : N + 1 ≤ c * (2 * 41 ^ 2))
    (hs0 : ∀ i : ℕ, i < i0 → (c * 2 ^ i - 1).Prime → c * 2 ^ i - 1 ∈ near)
    (hs1 : ∀ i : ℕ, i < i1 → (c * (2 ^ i * 41) - 1).Prime → c * (2 ^ i * 41) - 1 ∈ near) :
    ∀ i j : ℕ, (c * (2 ^ i * 41 ^ j) - 1).Prime →
      c * (2 ^ i * 41 ^ j) - 1 ∈ near ∨ N ≤ c * (2 ^ i * 41 ^ j) - 1 := by
  intro i j hp
  by_cases hj0 : j = 0
  · subst j
    rw [pow_zero, mul_one] at hp ⊢
    by_cases hi : i < i0
    · exact Or.inl (hs0 i hi hp)
    · right
      have hpow : 2 ^ i0 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h := hN0.trans (Nat.mul_le_mul_left c hpow)
      omega
  by_cases hj1 : j = 1
  · subst j
    rw [pow_one] at hp ⊢
    by_cases hi : i < i1
    · exact Or.inl (hs1 i hi hp)
    · right
      have hpow : 2 ^ i1 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h := hN1.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul_right 41 hpow))
      omega
  by_cases hi : i = 0
  · subst i
    rw [pow_zero, one_mul] at hp ⊢
    exfalso
    have hodd : (c * 41 ^ j) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hcodd]
      norm_num
    have hzj : 41 ≤ (41 : ℕ) ^ j := Nat.le_self_pow hj0 41
    have hbig : 3 * 3 ≤ c * 41 ^ j := Nat.mul_le_mul hc (le_trans (by decide) hzj)
    rcases hp.eq_two_or_odd with h2 | h2 <;> omega
  right
  have h2i : 2 ≤ (2 : ℕ) ^ i :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hzj : (41 : ℕ) ^ 2 ≤ 41 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have h := hN2.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul h2i hzj))
  omega

private theorem forms13 : ∀ i j : ℕ, (13 * (2 ^ i * 41 ^ j) - 1).Prime →
    13 * (2 ^ i * 41 ^ j) - 1 ∈ ({103, 1663, 2131} : Finset ℕ) ∨
      3301 ≤ 13 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 8) (i1 := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp

private theorem forms127 : ∀ i j : ℕ, (127 * (2 ^ i * 41 ^ j) - 1).Prime →
    127 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      32511 ≤ 127 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 8) (i1 := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem forms163 : ∀ i j : ℕ, (163 * (2 ^ i * 41 ^ j) - 1).Prime →
    163 * (2 ^ i * 41 ^ j) - 1 ∈ ({1303} : Finset ℕ) ∨
      26731 ≤ 163 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 8) (i1 := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp

private theorem forms1663 : ∀ i j : ℕ, (1663 * (2 ^ i * 41 ^ j) - 1).Prime →
    1663 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      212863 ≤ 1663 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 7) (i1 := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem forms3361 : ∀ i j : ℕ, (3361 * (2 ^ i * 41 ^ j) - 1).Prime →
    3361 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      107551 ≤ 3361 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 5) (i1 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    omega

private theorem parent13_hard {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 13 ∣ p + 1) (hsq : ¬ 13 * 13 ∣ p + 1)
    (hlarge : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 41 → r ≠ 13 → r ∣ p + 1 → 127 ≤ r) :
    p ∈ ({103, 1663, 2131} : Finset ℕ) ∨ 3301 ≤ p := by
  obtain ⟨Q, hQ⟩ := hd
  have hQ0 : Q ≠ 0 := by rintro rfl; omega
  by_cases hall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ Q → r = 41
  · obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq (M := Q) (z := 41) hQ0 hall
    have he : p = 13 * (2 ^ i * 41 ^ j) - 1 := by rw [hij] at hQ; omega
    rw [he]
    exact forms13 i j (he ▸ hp)
  · right
    push Not at hall
    obtain ⟨r, hr, hr2, hrQ, hrz⟩ := hall
    have hr13 : r ≠ 13 := by
      rintro rfl
      exact hsq (by rw [hQ]; exact mul_dvd_mul_left 13 hrQ)
    have hrp : r ∣ p + 1 := by rw [hQ]; exact Dvd.dvd.mul_left hrQ 13
    have hrl := hlarge r hr hr2 hrz hr13 hrp
    have hQev : 2 ∣ Q := by
      have hmod : (13 * Q) % 2 = 0 := by rw [← hQ]; omega
      rw [Nat.mul_mod] at hmod
      omega
    have hmul : 2 * r ∣ Q := (Nat.prime_two.coprime_iff_not_dvd.mpr
      (hr.odd_of_ne_two hr2).not_two_dvd_nat).mul_dvd_of_dvd_of_dvd hQev hrQ
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hQ0) hmul
    omega

open OMA.Erdos1052Z79 (zleaves_except_set)

private theorem leaves41 {L : Finset ℕ}
    (hL : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41)
    (hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight x ≤ leafCap := by
  classical
  let Q := L.filter (fun x => 41 ∣ x + 1)
  let T : Finset ℕ := {163, 3361, 41983, 53791}
  let R := Q.filter (fun x => x ∉ T)
  have hfirst : ∀ k : ℕ, 1 ≤ k → k ≤ 12 → (2 ^ k * 41 - 1).Prime → 2 ^ k * 41 - 1 ∈ T := by
    intro k hk hk12 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hsecond : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → (2 ^ k * 41 ^ 2 - 1).Prime → 2 ^ k * 41 ^ 2 - 1 ∈ T := by
    intro k hk hk10 hp
    interval_cases k <;> first | decide | norm_num at hp
  have htail : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ leafTail := by
    have h := zleaves_except_set (z := 41) (s := 12) (s2 := 10) (excluded := T) (by norm_num)
      (by decide) hfirst hsecond hL hf
    norm_num [leafTail] at h ⊢
    exact h
  have hQ : Q ⊆ T ∪ R := by
    intro x hx
    by_cases ht : x ∈ T
    · exact Finset.mem_union_left _ ht
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, ht⟩)
  have hR {x : ℕ} (hx : x ∈ R) : x ∈ L :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have hT : ∀ x ∈ T, 1 ≤ weight x := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num [weight, b163, b3361]
  have hQheight : ∏ x ∈ Q, weight x ≤ (∏ x ∈ T, weight x) * ∏ x ∈ R, weight x := by
    have hD : Disjoint T R := Finset.disjoint_left.mpr (fun x hx hr => (Finset.mem_filter.mp hr).2 hx)
    rw [← Finset.prod_union hD]
    exact Finset.prod_le_prod_of_subset_of_one_le hQ
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => (Finset.mem_union.mp hx).elim (hT x) (fun hr => (hβ x (hR hr)).1))
  have htW : ∏ x ∈ T, weight x = b163 * b3361 * (41984 / 41982) * (53792 / 53790) := by
    dsimp only [T]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [weight, b163, b3361]
  rw [htW] at hQheight
  unfold leafCap
  refine hQheight.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num [b163, b3361]))
  exact (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hR hx)).1)
    (fun x hx => (hβ x (hR hx)).2)).trans htail

/-- The remaining large z = 41 branch contains 1303 or 2131. -/
theorem requires_1303_or_2131 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) :
    1303 ∈ P ∨ 2131 ∈ P := by
  classical
  by_contra! hnear
  obtain ⟨hn1303, hn2131⟩ := hnear
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({41} : Finset ℕ) := fun c hc hcz =>
    hzP (Finset.mem_singleton.mp hcz ▸ hc)
  have h13P : 13 ∈ P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm he
  have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3P h5P h7P h13P h31
  have hbound := (OMA.Erdos1052Z41Further.additional_simple_prime_bounds hP hzP E hm4 hm he h127 h163).1
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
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
      rcases nx7 (z := 41) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp
          (by norm_num [weight, b7, b13, b1663])
    by_cases h13 : c = 13
    · subst c
      have hr : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 41 → r ≠ 13 → r ∣ p + 1 → 127 ≤ r := by
        intro r hr hr2 hr41 hr13 hrd
        have hn : r ∉ ({41} : Finset ℕ) := by simpa using hr41
        have hrl := hl r hr hr2 hn hrd
        have hrP := F1 r hr hr2 hn p hp hrd
        by_cases hin : r ∈ OMA.Erdos1052Z41Further.requiredSimplePrimes
        · simp only [OMA.Erdos1052Z41Further.requiredSimplePrimes, Finset.mem_insert,
            Finset.mem_singleton] at hin
          omega
        · exact (by decide : 127 ≤ 647).trans (hbound r hrP hin)
      rcases parent13_hard hpp hodd hd (F6 13 (by norm_num) (by decide) (hcz 13 hc) p hp) hr with hn | hfar
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl | rfl
        · exact (hn103 hp).elim
        · norm_num [weight, b13]
        · exact (hn2131 hp).elim
      · exact far_step (c := 13) (N := 3301) (by decide) hfar hwp
          (by norm_num [weight, b13, b1663])
    by_cases h127' : c = 127
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 127 (by norm_num) (by decide) (hcz 127 hc) p hp) hl (by decide)
          forms127 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 127) (N := 32511) (by decide) hfar hwp (by norm_num [weight, b127])
    by_cases h163' : c = 163
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 163 (by norm_num) (by decide) (hcz 163 hc) p hp) hl (by decide)
          forms163 with hnear | hfar
      · rw [Finset.mem_singleton.mp hnear] at hp
        exact (hn1303 hp).elim
      · exact far_step (c := 163) (N := 26731) (by decide) hfar hwp (by norm_num [weight, b163])
    by_cases h1663 : c = 1663
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 1663 (by norm_num) (by decide) (hcz 1663 hc) p hp) hl (by decide)
          forms1663 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 1663) (N := 212863) (by decide) hfar hwp (by norm_num [weight, b1663])
    by_cases h3361 : c = 3361
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 3361 (by norm_num) (by decide) (hcz 3361 hc) p hp) hl (by decide)
          forms3361 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 3361) (N := 107551) (by decide) hfar hwp (by norm_num [weight, b3361])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h127', h163', h1663, h3361])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨by linarith, h2⟩
  let C := (weight 3 * weight 7 * weight 31 * weight 127) * ((8192 / 8190) * (32768 / 32767))
  have hM : ∏ x ∈ L.filter (fun x => ¬ 41 ∣ x + 1), weight x ≤ C := by
    apply mersenne_bound_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · norm_num [weight, b7, b13, b1663, b127]
  have hZ : ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight x ≤ leafCap := leaves41 hL hf hβ
  have hC0 : 0 ≤ C := by norm_num [C, weight, b7, b13, b1663, b127]
  have hX : ∏ x ∈ L, weight x ≤ C * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 41 ^ 3 : ℕ) : ℚ) / ((41 ^ 3 : ℕ) : ℚ)) *
      (C * leafCap) < 2 := by norm_num [C, weight, b7, b13, b1663, b127, leafCap, leafTail, b163, b3361]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he)
    hC0 (by norm_num [leafCap, leafTail, b163, b3361]) (le_refl leafCap) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- In a large-exponent z = 41 case, 1303 or 2131 divides the number. -/
theorem divisor_1303_or_2131_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) : 1303 ∣ n ∨ 2131 ∣ n := by
  have hd163 := OMA.Erdos1052Z41Further.divisor_163_of_large_h2 h hS he h4 ha
  obtain ⟨hd127, hd103⟩ := OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 ha
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 41 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  have hzP : 41 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 41)
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp41 : p ≠ 41) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2,
      Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun hpz => hp41 (Finset.mem_singleton.mp hpz)⟩
  have hr := requires_1303_or_2131 hP hzP E h4 (by omega) (by omega)
    (mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127)
    (mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163)
    (fun hp => hd103 (dvd_of_mem 103 hp))
  exact hr.imp (dvd_of_mem 1303) (dvd_of_mem 2131)

end OMA.Erdos1052Z41Without1303

namespace OMA.Erdos1052Z23Requires823

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 lower_kill kill_7_13_31 kill_7_13_103_127 nx7 nx13 far_step
    kept_parent_form table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)

private def b733 : ℚ := (734 / 733) * (775514 / 775512)
private def b16921 : ℚ := (16922 / 16921) * (135368 / 135366)
private def b16927 : ℚ := (16928 / 16927) * (135416 / 135414)
private def b8461 : ℚ := (8462 / 8461) * b16921
private def b4231 : ℚ := (4232 / 4231) * b8461
private def b103 : ℚ := (104 / 103) * (13184 / 13182)
private def b13 : ℚ := (14 / 13) * b103
private def b7 : ℚ := (8 / 7) * b13
private def b367 : ℚ := (368 / 367) * b733
private def b1471 : ℚ := (1472 / 1471) * (1506304 / 1506302)

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 13 then b13 else if p = 103 then b103 else if p = 31 ∨ p = 127 then 1 else
    if p = 367 then b367 else if p = 733 then b733 else if p = 1471 then b1471 else
    if p = 4231 then b4231 else if p = 8461 then b8461 else if p = 16921 then b16921 else
    if p = 16927 then b16927 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) (h127 : p ≠ 127) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, b7, b13, b103]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, b13, b103]
  by_cases h103 : p = 103
  · subst p; norm_num [weight, b103]
  by_cases h367 : p = 367
  · subst p; norm_num [weight, b367, b733]
  by_cases h733 : p = 733
  · subst p; norm_num [weight, b733]
  by_cases h1471 : p = 1471
  · subst p; norm_num [weight, b1471]
  by_cases h4231 : p = 4231
  · subst p; norm_num [weight, b4231, b8461, b16921]
  by_cases h8461 : p = 8461
  · subst p; norm_num [weight, b8461, b16921]
  by_cases h16921 : p = 16921
  · subst p; norm_num [weight, b16921]
  by_cases h16927 : p = 16927
  · subst p; norm_num [weight, b16927]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h103,
    h31, h127, or_self, if_false, if_neg h367, if_neg h733, if_neg h1471, if_neg h4231, if_neg h8461,
    if_neg h16921, if_neg h16927]
  exact ⟨one_add_le_B hp, le_rfl⟩

open OMA.Erdos1052Z23 (kept_parent_cases parent_forms forms367 tail exceptions tail_bound)
open OMA.Erdos1052Z23No733 (forms103 forms1471)

private def initialLeafWeight : ℚ :=
  b367 * (b1471 * ((94208 / 94206) * (b4231 * (b16927 * (194672 / 194670)))))

private def leafBound : ℚ := initialLeafWeight * tail

private theorem leaves23 {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23)
    (hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight x ≤ leafBound := by
  classical
  let Q := L.filter (fun x => 23 ∣ x + 1)
  let R := Q.filter (fun x => x ∉ exceptions)
  have hRsub : R ⊆ L := fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have htail := tail_bound (fun x hx => (hLp x (hRsub hx)).1)
    (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun x hx => by
      have hxL := hRsub hx
      have hz := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 23)
        (by omega) (hleaf x hxL)
      refine ⟨k, j, ?_, ?_, he⟩
      · by_contra! hk
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at he
        have ho := (hLp x hxL).1.eq_two_or_odd.resolve_left (hLp x hxL).2
        have hzo : (23 ^ j : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
        omega
      · by_contra! hj
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero, mul_one] at he
        rw [he] at hz
        have hprim : Nat.Prime 23 := by norm_num
        have hh := (Nat.prime_dvd_prime_iff_eq hprim Nat.prime_two).mp (hprim.dvd_of_dvd_pow hz)
        omega)
  have hsub : Q ⊆ exceptions ∪ R := by
    intro x hx
    by_cases hm : x ∈ exceptions
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hm⟩)
  have hdis : Disjoint exceptions R := Finset.disjoint_left.mpr (fun x hx hxR =>
    (Finset.mem_filter.mp hxR).2 hx)
  have hK : ∏ x ∈ exceptions, weight x = initialLeafWeight := by
    unfold exceptions
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [initialLeafWeight, weight]
  have hleft : ∏ x ∈ Q, weight x ≤ initialLeafWeight * ∏ x ∈ R, weight x := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := weight) hsub
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => by
        rcases Finset.mem_union.mp hx with hxE | hxR
        · simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hxE
          rcases hxE with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight, b367, b1471, b733, b4231, b8461, b16921, b16927]
        · exact (hβ x (hRsub hxR)).1)
    rwa [Finset.prod_union hdis, hK] at h
  have hright : ∏ x ∈ R, weight x ≤ ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hRsub hx)).1)
      (fun x hx => (hβ x (hRsub hx)).2)
  exact hleft.trans (mul_le_mul_of_nonneg_left (hright.trans htail) (by norm_num [initialLeafWeight, b367, b1471, b733, b4231, b8461, b16921, b16927]))

private theorem forms733 : ∀ i j : ℕ, (733 * (2 ^ i * 23 ^ j) - 1).Prime →
    733 * (2 ^ i * 23 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      775513 ≤ 733 * (2 ^ i * 23 ^ j) - 1 := by
  apply parent_forms (i0 := 11) (i1 := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem forms4231 : ∀ i j : ℕ, (4231 * (2 ^ i * 23 ^ j) - 1).Prime →
    4231 * (2 ^ i * 23 ^ j) - 1 ∈ ({8461} : Finset ℕ) ∨
      33847 ≤ 4231 * (2 ^ i * 23 ^ j) - 1 := by
  apply parent_forms (i0 := 3) (i1 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    omega

private theorem forms8461 : ∀ i j : ℕ, (8461 * (2 ^ i * 23 ^ j) - 1).Prime →
    8461 * (2 ^ i * 23 ^ j) - 1 ∈ ({16921} : Finset ℕ) ∨
      67687 ≤ 8461 * (2 ^ i * 23 ^ j) - 1 := by
  apply parent_forms (i0 := 3) (i1 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    omega

private theorem forms16921 : ∀ i j : ℕ, (16921 * (2 ^ i * 23 ^ j) - 1).Prime →
    16921 * (2 ^ i * 23 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      135367 ≤ 16921 * (2 ^ i * 23 ^ j) - 1 := by
  apply parent_forms (i0 := 3) (i1 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    omega

private theorem forms16927 : ∀ i j : ℕ, (16927 * (2 ^ i * 23 ^ j) - 1).Prime →
    16927 * (2 ^ i * 23 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      135415 ≤ 16927 * (2 ^ i * 23 ^ j) - 1 := by
  apply parent_forms (i0 := 3) (i1 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    omega

/-- For repeated prime 23, the balance with 103 and a 2-exponent at least 22 requires 823. -/
theorem excludes_large_balance_without_823 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 23 ∉ P)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h103P : 103 ∈ P) (hn823 : 823 ∉ P) : False := by
  classical
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({23} : Finset ℕ) := fun c hc hcz =>
    hzP (Finset.mem_singleton.mp hcz ▸ hc)
  have h13P : 13 ∈ P := F1 13 (by decide) (by decide) (by decide) 103 h103P (by decide)
  have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3P h5P h7P h13P h31
  have hn127 : 127 ∉ P := fun h127 => kill_7_13_103_127 hP hz E h3P h5P h7P h13P h103P h127
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le
      (fun heq => hn31 (heq ▸ hp)) (fun heq => hn127 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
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
      rcases nx7 (z := 23) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp
          (by norm_num [weight, b7, b13, b103])
    by_cases h13 : c = 13
    · subst c
      rcases nx13 (z := 23) (by decide) hpp hd
        (F6 13 (by decide) (by decide) (hcz 13 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b13]
      · exact far_step (c := 13) (N := 883) (by decide) hfar hwp
          (by norm_num [weight, b13, b103])
    by_cases h103 : c = 103
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 103 (by norm_num) (by decide) (hcz 103 hc) p hp) hl (by decide)
          forms103 with hnear | hfar
      · have h : p = 823 := Finset.mem_singleton.mp hnear
        subst p
        exact (hn823 hp).elim
      · exact far_step (c := 103) (N := 13183) (by decide) hfar hwp
          (by norm_num [weight, b103])
    by_cases h367 : c = 367
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 367 (by norm_num) (by decide) (hcz 367 hc) p hp) hl (by decide)
          forms367 with hnear | hfar
      · have h : p = 733 := Finset.mem_singleton.mp hnear
        subst p
        norm_num [weight, b367]
      · exact far_step (c := 367) (N := 11743) (by decide) hfar hwp (by norm_num [weight, b367, b733])
    by_cases h733 : c = 733
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 733 (by norm_num) (by decide) (hcz 733 hc) p hp) hl (by decide)
          forms733 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 733) (N := 775513) (by decide) hfar hwp (by norm_num [weight, b733])
    by_cases h4231 : c = 4231
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 4231 (by norm_num) (by decide) (hcz 4231 hc) p hp) hl (by decide)
          forms4231 with hnear | hfar
      · have h : p = 8461 := Finset.mem_singleton.mp hnear
        subst p
        norm_num [weight, b4231]
      · exact far_step (c := 4231) (N := 33847) (by decide) hfar hwp (by norm_num [weight, b4231, b8461, b16921])
    by_cases h8461 : c = 8461
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 8461 (by norm_num) (by decide) (hcz 8461 hc) p hp) hl (by decide)
          forms8461 with hnear | hfar
      · have h : p = 16921 := Finset.mem_singleton.mp hnear
        subst p
        norm_num [weight, b8461]
      · exact far_step (c := 8461) (N := 67687) (by decide) hfar hwp (by norm_num [weight, b8461, b16921])
    by_cases h16921 : c = 16921
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 16921 (by norm_num) (by decide) (hcz 16921 hc) p hp) hl (by decide)
          forms16921 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 16921) (N := 135367) (by decide) hfar hwp (by norm_num [weight, b16921])
    by_cases h16927 : c = 16927
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 16927 (by norm_num) (by decide) (hcz 16927 hc) p hp) hl (by decide)
          forms16927 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 16927) (N := 135415) (by decide) hfar hwp (by norm_num [weight, b16927])
    by_cases h1471 : c = 1471
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 1471 (by norm_num) (by decide) (hcz 1471 hc) p hp) hl (by decide)
          forms1471 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 1471) (N := 1506303) (by decide) hfar hwp (by norm_num [weight, b1471])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h127 : c ≠ 127 := fun heq => hn127 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h103, h31, h127, h367, h733, h1471, h4231, h8461, h16921, h16927])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight 3 * weight 7 * weight 31 * weight 127) * ((8192 / 8190) * (32768 / 32767))
  have hM : ∏ x ∈ L.filter (fun x => ¬ 23 ∣ x + 1), weight x ≤ C := by
    apply mersenne_bound_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · norm_num [weight, b7, b13, b103]
  have hZ : ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight x ≤ leafBound := leaves23 hL hf hβ
  have hC0 : 0 ≤ C := by norm_num [C, weight, b7, b13, b103]
  have hX : ∏ x ∈ L, weight x ≤ C * leafBound := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 23 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 23 ^ 3 : ℕ) : ℚ) / ((23 ^ 3 : ℕ) : ℚ)) *
      (C * leafBound) < 2 := by norm_num [C, weight, b7, b13, b103, leafBound,
        initialLeafWeight, tail, b367, b1471, b733, b4231, b8461, b16921, b16927]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (23 : ℕ)) (le_refl 23) he)
    hC0 (by norm_num [leafBound, initialLeafWeight, tail, b367, b1471, b733, b4231, b8461, b16921, b16927]) (le_refl leafBound) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- If the repeated odd prime is 23 and H2 has 2-exponent greater than 21,
then 823 divides the number. -/
theorem divisor_823_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) : 823 ∣ n := by
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have hzP : 23 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 23)
  have memP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hp23 : p ≠ 23) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun ht => hp23 (Finset.mem_singleton.mp ht)⟩
  have h103 := (OMA.Erdos1052Z23.h2_z23_large_requires_103 h hS he h4 ha).1
  have h103P := memP 103 (by norm_num) (by decide) (by decide) h103
  have he2 : 2 ≤ n.factorization 23 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 23).mpr rfl).2.2
  by_contra hd
  exact excludes_large_balance_without_823 hP hzP E h4 (by omega) (by omega) h103P
    (fun hmem => hd ((Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).1)).2.1))

end OMA.Erdos1052Z23Requires823

namespace OMA.Erdos1052Z23Requires4231

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 lower_kill kill_7_13_31 kill_7_13_103_127 nx7 nx13 far_step
    kept_parent_form table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)

private def b733 : ℚ := (734 / 733) * (775514 / 775512)
private def b16927 : ℚ := (16928 / 16927) * (135416 / 135414)
private def b4231 : ℚ := 1
private def b823 : ℚ := (824 / 823) * (105344 / 105342)
private def b103 : ℚ := (104 / 103) * b823
private def b13 : ℚ := (14 / 13) * b103
private def b7 : ℚ := (8 / 7) * b13
private def b367 : ℚ := (368 / 367) * b733
private def b1471 : ℚ := 1

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 13 then b13 else if p = 103 then b103 else if p = 31 ∨ p = 127 then 1 else
    if p = 367 then b367 else if p = 733 then b733 else if p = 1471 then b1471 else
    if p = 4231 then b4231 else if p = 823 then b823 else
    if p = 16927 then b16927 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) (h127 : p ≠ 127)
    (h1471 : p ≠ 1471) (h4231 : p ≠ 4231) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, b7, b13, b103, b823]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, b13, b103, b823]
  by_cases h103 : p = 103
  · subst p; norm_num [weight, b103, b823]
  by_cases h367 : p = 367
  · subst p; norm_num [weight, b367, b733]
  by_cases h733 : p = 733
  · subst p; norm_num [weight, b733]
  by_cases h823 : p = 823
  · subst p; norm_num [weight, b823]
  by_cases h16927 : p = 16927
  · subst p; norm_num [weight, b16927]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h103,
    h31, h127, or_self, if_false, if_neg h367, if_neg h733, if_neg h1471, if_neg h4231, if_neg h823, if_neg h16927]
  exact ⟨one_add_le_B hp, le_rfl⟩

open OMA.Erdos1052Z23 (kept_parent_cases forms367 tail exceptions tail_bound)
open OMA.Erdos1052Z23No733 (forms103 forms823)
open OMA.Erdos1052Z23Requires823 (forms733 forms16927)

private def initialLeafWeight : ℚ :=
  b367 * (b1471 * ((94208 / 94206) * (b4231 * (b16927 * (194672 / 194670)))))

private def leafBound : ℚ := initialLeafWeight * tail

private theorem leaves23 {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23)
    (hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight x ≤ leafBound := by
  classical
  let Q := L.filter (fun x => 23 ∣ x + 1)
  let R := Q.filter (fun x => x ∉ exceptions)
  have hRsub : R ⊆ L := fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have htail := tail_bound (fun x hx => (hLp x (hRsub hx)).1)
    (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun x hx => by
      have hxL := hRsub hx
      have hz := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 23)
        (by omega) (hleaf x hxL)
      refine ⟨k, j, ?_, ?_, he⟩
      · by_contra! hk
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at he
        have ho := (hLp x hxL).1.eq_two_or_odd.resolve_left (hLp x hxL).2
        have hzo : (23 ^ j : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
        omega
      · by_contra! hj
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero, mul_one] at he
        rw [he] at hz
        have hprim : Nat.Prime 23 := by norm_num
        have hh := (Nat.prime_dvd_prime_iff_eq hprim Nat.prime_two).mp (hprim.dvd_of_dvd_pow hz)
        omega)
  have hsub : Q ⊆ exceptions ∪ R := by
    intro x hx
    by_cases hm : x ∈ exceptions
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hm⟩)
  have hdis : Disjoint exceptions R := Finset.disjoint_left.mpr (fun x hx hxR =>
    (Finset.mem_filter.mp hxR).2 hx)
  have hK : ∏ x ∈ exceptions, weight x = initialLeafWeight := by
    unfold exceptions
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [initialLeafWeight, weight]
  have hleft : ∏ x ∈ Q, weight x ≤ initialLeafWeight * ∏ x ∈ R, weight x := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := weight) hsub
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => by
        rcases Finset.mem_union.mp hx with hxE | hxR
        · simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hxE
          rcases hxE with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight, b367, b1471, b733, b4231, b16927]
        · exact (hβ x (hRsub hxR)).1)
    rwa [Finset.prod_union hdis, hK] at h
  have hright : ∏ x ∈ R, weight x ≤ ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hRsub hx)).1)
      (fun x hx => (hβ x (hRsub hx)).2)
  exact hleft.trans (mul_le_mul_of_nonneg_left (hright.trans htail) (by norm_num [initialLeafWeight, b367, b1471, b733, b4231, b16927]))

/-- In the large z = 23 case with no factor 1471, the balance forces 4231. -/
theorem excludes_large_balance_without_4231 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 23 ∉ P)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h103P : 103 ∈ P) (hn1471 : 1471 ∉ P) (hn4231 : 4231 ∉ P) : False := by
  classical
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({23} : Finset ℕ) := fun c hc hcz =>
    hzP (Finset.mem_singleton.mp hcz ▸ hc)
  have h13P : 13 ∈ P := F1 13 (by decide) (by decide) (by decide) 103 h103P (by decide)
  have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3P h5P h7P h13P h31
  have hn127 : 127 ∉ P := fun h127 => kill_7_13_103_127 hP hz E h3P h5P h7P h13P h103P h127
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le
      (fun heq => hn31 (heq ▸ hp)) (fun heq => hn127 (heq ▸ hp))
      (fun heq => hn1471 (heq ▸ hp)) (fun heq => hn4231 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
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
      rcases nx7 (z := 23) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp
          (by norm_num [weight, b7, b13, b103, b823])
    by_cases h13 : c = 13
    · subst c
      rcases nx13 (z := 23) (by decide) hpp hd
        (F6 13 (by decide) (by decide) (hcz 13 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b13]
      · exact far_step (c := 13) (N := 883) (by decide) hfar hwp
          (by norm_num [weight, b13, b103, b823])
    by_cases h103 : c = 103
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 103 (by norm_num) (by decide) (hcz 103 hc) p hp) hl (by decide)
          forms103 with hnear | hfar
      · have h : p = 823 := Finset.mem_singleton.mp hnear
        subst p
        norm_num [weight, b103]
      · exact far_step (c := 103) (N := 13183) (by decide) hfar hwp
          (by norm_num [weight, b103, b823])
    by_cases h367 : c = 367
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 367 (by norm_num) (by decide) (hcz 367 hc) p hp) hl (by decide)
          forms367 with hnear | hfar
      · have h : p = 733 := Finset.mem_singleton.mp hnear
        subst p
        norm_num [weight, b367]
      · exact far_step (c := 367) (N := 11743) (by decide) hfar hwp (by norm_num [weight, b367, b733])
    by_cases h733 : c = 733
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 733 (by norm_num) (by decide) (hcz 733 hc) p hp) hl (by decide)
          forms733 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 733) (N := 775513) (by decide) hfar hwp (by norm_num [weight, b733])
    by_cases h823 : c = 823
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 823 (by norm_num) (by decide) (hcz 823 hc) p hp) hl (by decide)
          forms823 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 823) (N := 105343) (by decide) hfar hwp (by norm_num [weight, b823])
    by_cases h16927 : c = 16927
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 16927 (by norm_num) (by decide) (hcz 16927 hc) p hp) hl (by decide)
          forms16927 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 16927) (N := 135415) (by decide) hfar hwp (by norm_num [weight, b16927])
    have h1471 : c ≠ 1471 := fun heq => hn1471 (heq ▸ hc)
    have h4231 : c ≠ 4231 := fun heq => hn4231 (heq ▸ hc)
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h127 : c ≠ 127 := fun heq => hn127 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h103, h31, h127, h367, h733, h1471, h4231, h823, h16927])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight 3 * weight 7 * weight 31 * weight 127) * ((8192 / 8190) * (32768 / 32767))
  have hM : ∏ x ∈ L.filter (fun x => ¬ 23 ∣ x + 1), weight x ≤ C := by
    apply mersenne_bound_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · norm_num [weight, b7, b13, b103, b823]
  have hZ : ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight x ≤ leafBound := leaves23 hL hf hβ
  have hC0 : 0 ≤ C := by norm_num [C, weight, b7, b13, b103, b823]
  have hX : ∏ x ∈ L, weight x ≤ C * leafBound := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 23 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 23 ^ 3 : ℕ) : ℚ) / ((23 ^ 3 : ℕ) : ℚ)) *
      (C * leafBound) < 2 := by norm_num [C, weight, b7, b13, b103, b823, leafBound,
        initialLeafWeight, tail, b367, b1471, b733, b4231, b16927]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (23 : ℕ)) (le_refl 23) he)
    hC0 (by norm_num [leafBound, initialLeafWeight, tail, b367, b1471, b733, b4231, b16927]) (le_refl leafBound) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- If the repeated odd prime is 23 and H2 has 2-exponent greater than 21,
then 4231 divides the number. -/
theorem divisor_4231_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) : 4231 ∣ n := by
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have hzP : 23 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 23)
  have memP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hp23 : p ≠ 23) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun ht => hp23 (Finset.mem_singleton.mp ht)⟩
  have h103 := (OMA.Erdos1052Z23.h2_z23_large_requires_103 h hS he h4 ha).1
  have h103P := memP 103 (by norm_num) (by decide) (by decide) h103
  have he2 : 2 ≤ n.factorization 23 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 23).mpr rfl).2.2
  have d823 := OMA.Erdos1052Z23Requires823.divisor_823_of_large_h2 h hS he h4 ha
  have d733 := (OMA.Erdos1052Z23No733.divisors_of_large_h2 h hS he h4 ha).1
  have h823P := memP 823 (by norm_num) (by decide) (by decide) d823
  have h733P := memP 733 (by norm_num) (by decide) (by decide) d733
  have bound := (OMA.Erdos1052Z23No733.additional_simple_prime_bounds hP E h4 h103P h733P).2.1 h823P
  have hn1471 : 1471 ∉ P := by
    intro h1471
    have hn : 1471 ∉ insert 823 OMA.Erdos1052Z23No733.requiredSimplePrimes := by decide
    exact (by decide : ¬ 1840 ≤ 1471) (bound 1471 h1471 hn)
  by_contra hd
  exact excludes_large_balance_without_4231 hP hzP E h4 (by omega) (by omega) h103P hn1471
    (fun hmem => hd ((Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).1)).2.1))

end OMA.Erdos1052Z23Requires4231

namespace OMA.Erdos1052Z53With421

open scoped BigOperators

private theorem power_eq_one_of_mod {q a d : ℕ}
    (h : a ^ d % q = 1 % q) : (a : ZMod q) ^ d = 1 := by
  simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' (a ^ d) 1 q).mpr h

private theorem no_root_of_odd_period {q a d : ℕ} (hd : Odd d)
    (ha : (a : ZMod q) ^ d = 1) (hq : (-1 : ZMod q) ≠ 1) (i : ℕ) :
    ¬ q ∣ a ^ i + 1 := by
  intro hdiv
  have hzero := (ZMod.natCast_eq_zero_iff (a ^ i + 1) q).mpr hdiv
  push_cast at hzero
  have hneg : (a : ZMod q) ^ i = -1 := eq_neg_of_add_eq_zero_left hzero
  have hz : ((a : ZMod q) ^ i) ^ d = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ha, one_pow]
  rw [hneg, hd.neg_pow, one_pow] at hz
  exact hq hz

private theorem no_odd_period_root_of_dvd {q a d t e : ℕ} (hd : d ∣ e) (ht : Odd t)
    (hp : (a : ZMod q) ^ (d * t) = 1) (hq : (-1 : ZMod q) ≠ 1) :
    ¬ q ∣ a ^ e + 1 := by
  obtain ⟨k, rfl⟩ := hd
  rw [pow_mul]
  rw [pow_mul] at hp
  exact no_root_of_odd_period ht (by simpa only [Nat.cast_pow] using hp) hq k

private theorem no_two_root_421 {m : ℕ} (hm4 : m % 4 = 2) (hm20 : m % 20 ≠ 10) :
    ¬ 421 ∣ 2 ^ m + 1 := by
  intro hdiv
  have hzero := (ZMod.natCast_eq_zero_iff ((2 : ℕ) ^ m + 1) 421).mpr hdiv
  push_cast at hzero
  have hneg : (2 : ZMod 421) ^ m = -1 := eq_neg_of_add_eq_zero_left hzero
  have hpow : ((2 : ZMod 421) ^ 84) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hneg, (by decide : Even (84 : ℕ)).neg_pow, one_pow]
  have hprime : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have horder : orderOf ((2 : ZMod 421) ^ 84) = 5 := by
    apply orderOf_eq_prime
    · rw [← pow_mul]
      exact power_eq_one_of_mod (q := 421) (a := 2) (d := 420) (by
        rw [show (420 : ℕ) = 84 * 5 by decide, pow_mul, Nat.pow_mod]
        decide)
    · intro hone
      have hcast : (((2 : ℕ) ^ 84 : ℕ) : ZMod 421) = ((1 : ℕ) : ZMod 421) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hone
      exact (by decide : ¬ (2 : ℕ) ^ 84 % 421 = 1 % 421)
        ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast)
  have h5 : 5 ∣ m := by
    rw [← horder]
    exact orderOf_dvd_iff_pow_eq_one.mpr hpow
  omega

private theorem supplier_of_mem {m e q : ℕ} {P : Finset ℕ}
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hq : q.Prime) (hqP : q ∈ P) (h2 : ¬ q ∣ 2 ^ m + 1) (hz : ¬ q ∣ 53 ^ e + 1) :
    ∃ p ∈ P, q ∣ p + 1 := by
  have hprod := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hqP).mul_left (2 ^ (m + 1) * 53 ^ e)
  rw [← E] at hprod
  rcases hq.dvd_mul.mp hprod with hpow | hprod
  · rcases hq.dvd_mul.mp hpow with hpow | hpow
    · exact (h2 hpow).elim
    · exact (hz (by simpa only [Nat.add_comm] using hpow)).elim
  · exact (Prime.dvd_finsetProd_iff hq.prime _).mp hprod

/-- The root factors of the H2 balance cannot supply 127 or 421. -/
theorem required_simple_suppliers {m e : ℕ} {P : Finset ℕ}
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm20 : m % 20 ≠ 10) (he : 32 ∣ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) :
    (∃ p ∈ P, 127 ∣ p + 1) ∧ (∃ p ∈ P, 421 ∣ p + 1) := by
  constructor
  · exact supplier_of_mem E (by norm_num) h127
      (no_root_of_odd_period (q := 127) (a := 2) (d := 7) (by decide) (by decide) (by decide) m)
      (no_odd_period_root_of_dvd (q := 127) (a := 53) (t := 63) he (by decide)
        (power_eq_one_of_mod (q := 127) (a := 53) (d := 2016) (by
          rw [show (2016 : ℕ) = 32 * 63 by decide, pow_mul, Nat.pow_mod]
          decide)) (by decide))
  · exact supplier_of_mem E (by norm_num) h421 (no_two_root_421 hm4 hm20)
      (no_odd_period_root_of_dvd (q := 421) (a := 53) (t := 105) he (by decide)
        (power_eq_one_of_mod (q := 421) (a := 53) (d := 3360) (by
          rw [show (3360 : ℕ) = 32 * 105 by decide, pow_mul, Nat.pow_mod]
          decide)) (by decide))

end OMA.Erdos1052Z53With421
