import Erdos1052H2Z41Source2751458011

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private even_supplier_multiplier cofactor_exponents_below from Erdos1052H2Z41LeafSources
open private prime_2751458011 from Erdos1052H2Z41SharedPairDivisibility
open private exact_lower_cutoff from Erdos1052H2Z41SharedSourceCore
open private no_even_root166783 source_of_no_roots from Erdos1052H2Z41With26407Cap

private def allowedFactors : Finset ℕ := {3361, 166783, 2096893}

private def cofactors : Fin 4 → ℕ := ![1, 3361, 166783, 2096893]

private theorem cofactor_list_complete :
    ∀ D ∈ allowedFactors.powerset, ∏ r ∈ D, r < 16777216 →
      ∃ a : Fin 4, cofactors a = ∏ r ∈ D, r := by decide

private def rowDivisors (i : ℕ) : Array ℕ :=
  match i with
  | 0 => #[11, 0, 5, 5, 3, 3, 3, 0, 13, 19, 0, 0, 3, 0, 0, 0, 479]
  | 1 => #[3, 3, 3, 3, 13, 293, 109, 0, 3, 3, 0, 0, 11, 0, 0, 0, 3]
  | 2 => #[7, 7, 7, 7, 3, 3, 0, 0, 7, 0, 0, 0, 3, 0, 0, 0, 7]
  | 3 => #[3, 3, 3, 3, 5, 5, 0, 0, 3, 0, 0, 0, 5]
  | 4 => #[17, 167, 5, 0, 3, 3, 0, 0, 11, 0, 0, 0, 3]
  | 5 => #[3, 3, 3, 0, 19, 197, 0, 0, 3, 0, 0, 0, 9209]
  | 6 => #[59, 7936751, 17, 0, 3, 3, 0, 0, 6287, 0, 0, 0, 3]
  | 7 => #[3, 3, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 5]
  | 8 => #[7, 7, 0, 0, 3, 0, 0, 0, 7]
  | 9 => #[3, 3, 0, 0, 36901, 0, 0, 0, 3]
  | 10 => #[11, 47, 0, 0, 3, 0, 0, 0, 19]
  | 11 => #[3, 3, 0, 0, 5, 0, 0, 0, 3]
  | 12 => #[17, 181, 0, 0, 3, 0, 0, 0, 13]
  | 13 => #[3, 0, 0, 0, 13, 0, 0, 0, 3]
  | 14 => #[7, 0, 0, 0, 3]
  | 15 => #[3, 0, 0, 0, 5]
  | 16 => #[48805381, 0, 0, 0, 3]
  | 17 => #[3, 0, 0, 0, 11]
  | 18 => #[19, 0, 0, 0, 3]
  | 19 => #[3]
  | 20 => #[7]
  | 21 => #[3]
  | 22 => #[710909]
  | 23 => #[3]
  | _ => #[]

private def checkedCell (i : Fin 24) (j : Fin 5) (a : Fin 4) : Bool :=
  let t := 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactors a
  let p := 2 * 22539944026111 * t - 1
  let d := (rowDivisors i).getD ((j : ℕ) * 4 + (a : ℕ)) 0
  if t < 16777216 ∧ p ≠ 151513503743518141 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

set_option maxHeartbeats 1600000 in
private theorem checked_rows (i : Fin 24) :
    (List.finRange 5).all (fun j => (List.finRange 4).all (checkedCell i j)) = true := by
  fin_cases i <;> rfl

private theorem prime_in_table (i : Fin 24) (j : Fin 5) (a : Fin 4) {p t : ℕ}
    (hform : 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactors a = t)
    (ht : t < 16777216) (hpEq : p = 2 * 22539944026111 * t - 1)
    (hp : p.Prime) : p = 151513503743518141 := by
  by_contra hne
  have h := (List.all_eq_true.mp ((List.all_eq_true.mp (checked_rows i)) j (by simp))) a (by simp)
  have hband : t < 16777216 ∧ p ≠ 151513503743518141 := ⟨ht, hne⟩
  have hd : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors i).getD ((j : ℕ) * 4 + (a : ℕ)) 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell, hform, ← hpEq, if_pos hband] using h
  obtain ⟨d, h1, h2, hdiv⟩ := hd
  exact Nat.not_prime_of_dvd_of_lt hdiv h1 h2 hp

/-- With the shared source and 22539944026111 present, only 151513503743518141
can supply 22539944026111 among simple primes below 756315019107947773951. -/
theorem simple_source_gap_for_22539944026111 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hCore : sharedSourceCore ⊆ P) (h225 : 22539944026111 ∈ P)
    (hp : p ∈ P) (hd : 22539944026111 ∣ p + 1) :
    p = 151513503743518141 ∨ 756315019107947773951 ≤ p := by
  by_cases hlarge : 756315019107947773951 ≤ p
  · exact Or.inr hlarge
  left
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h275 : 2751458011 ∈ P :=
    F1 2751458011 prime_2751458011 (by decide) (by decide) 22539944026111 h225 (by decide)
  let S := insert 2751458011 sharedSourceCore
  have hS : S ⊆ P := Finset.insert_subset h275 hCore
  have hout : p ∉ S := by
    have hNo : ∀ r ∈ S, ¬ 22539944026111 ∣ r + 1 := by decide
    exact fun hr => hNo p hr hd
  have hCut (r : ℕ) (hr : r ∈ P) (hOut : r ∉ S) : 16777216 ≤ r :=
    (by decide : 16777216 ≤ 1057839254).trans
      (exact_lower_cutoff .base hP E hCore hr
        (fun h => hOut (Finset.mem_insert_of_mem h)))
  have hClass : ∀ r ∈ S, r < 16777216 →
      r ∈ allowedFactors ∨ r = 5 ∨ ∃ u ∈ S, r ∣ u + 1 := by decide
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htSmall : t < 16777216 := by clear * - ht hlarge; omega
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hS hCut hClass
    hp hout ht htpos htSmall
  have hDpos : 0 < ∏ r ∈ D, r := by
    apply Finset.prod_pos
    intro r hr
    have h := hD hr
    simp only [allowedFactors, Finset.mem_insert, Finset.mem_singleton] at h
    omega
  have hDlt : ∏ r ∈ D, r < 16777216 :=
    (hform.symm ▸ Nat.le_mul_of_pos_left (∏ r ∈ D, r) (by positivity : 0 < 2 ^ i * 41 ^ j)).trans_lt htSmall
  obtain ⟨a, ha⟩ := cofactor_list_complete D (Finset.mem_powerset.mpr hD) hDlt
  have hbare : 2 ^ i * 41 ^ j < 16777216 :=
    (hform.symm ▸ Nat.le_mul_of_pos_right (2 ^ i * 41 ^ j) hDpos).trans_lt htSmall
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 24) (l := 5) hbare (by decide) (by decide)
  have hpEq : p = 2 * 22539944026111 * t - 1 := by rw [← ht, Nat.add_sub_cancel]
  exact prime_in_table ⟨i, hi⟩ ⟨j, hj⟩ a (by rw [ha, ← hform]) htSmall hpEq (hP p hp).1

/-- The small simple supplier 22539944026111 has a unique simple supplier
of its own when e is even. -/
theorem simple_source_exists_unique_for_22539944026111 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he : 2 ∣ e) (hCore : sharedSourceCore ⊆ P)
    (h225 : 22539944026111 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 22539944026111 ∣ p + 1 ∧
      (p = 151513503743518141 ∨ 756315019107947773951 ≤ p) :=
  source_of_no_roots hP E h225 (by decide)
    (no_even_root166783 (hP _ h225).1 (by decide) (by omega))
    (by rw [add_comm]; exact no_even_root166783 (hP _ h225).1 (by decide) he)
    (fun _ hp hd => simple_source_gap_for_22539944026111 hP E hm4 hCore h225 hp hd)

/-- If a small source of 3361 already occurs, the small source option
for 22539944026111 is ruled out. -/
theorem simple_source_bound_for_22539944026111_of_3361_source {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hCore : sharedSourceCore ⊆ P) (h225 : 22539944026111 ∈ P)
    (h3361Source : 14825182783 ∈ P ∨ 28194111487 ∈ P)
    (hp : p ∈ P) (hd : 22539944026111 ∣ p + 1) : 756315019107947773951 ≤ p := by
  rcases simple_source_gap_for_22539944026111 hP E hm4 hCore h225 hp hd with rfl | hlarge
  · have hz : Nat.Prime 41 := by norm_num
    have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
      fun c hc hcd => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
    obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
    have hUnique := F3 3361 (hP _ (hCore (by decide))).1 (by decide) (by decide)
      151513503743518141 hp
    rcases h3361Source with h148 | h281
    · exact (by decide : (151513503743518141 : ℕ) ≠ 14825182783)
        (hUnique _ h148 (by decide) (by decide)) |>.elim
    · exact (by decide : (151513503743518141 : ℕ) ≠ 28194111487)
        (hUnique _ h281 (by decide) (by decide)) |>.elim
  · exact hlarge

end OMA.Erdos1052Z41With26407
