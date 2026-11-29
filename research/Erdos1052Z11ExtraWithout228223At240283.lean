import Erdos1052Z11ValuationWith240283

namespace OMA.Erdos1052Z11ExtraWithout228223At240283

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_mul_le prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (lower_kill setup5)
open OMA.Erdos1052Z11ValuationWith240283 (core)

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

def expandedCore : Finset ℕ := insert 117127 (insert 131071 (insert 58321 core))

private def cofactors : List ℕ := [1, 1783, 1933, 240283, 58321, 117127, 131071]

private theorem factorization_le_of_lt_power {x q a : ℕ}
    (hx : x ≠ 0) (hq : q.Prime) (hlt : x < q ^ (a + 1)) :
    x.factorization q ≤ a := by
  by_contra! h
  have hdiv := (hq.pow_dvd_iff_le_factorization hx).mpr h
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hdiv)

private theorem sixty_one_dvd_seed {e : ℕ} (he : e % 4 = 2) :
    61 ∣ 1 + 11 ^ e := by
  obtain ⟨j, rfl⟩ : ∃ j, e = 4 * j + 2 := ⟨e / 4, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

private theorem cutoff_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : expandedCore ⊆ P) {p : ℕ} (hp : p ∈ P) (hn : p ∉ expandedCore) :
    160988 ≤ p := by
  by_contra! h
  have pos : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
  have bound : (p : ℚ) ≤ 160987 := by exact_mod_cast (Nat.le_of_lt_succ h)
  have hnum : (2 : ℚ) ≤ (1 + 1 / 160987) * ∏ q ∈ expandedCore, (1 + 1 / (q : ℚ)) := by
    decide +kernel
  apply lower_kill hP (by decide : Nat.Prime 11) E (Finset.insert_subset hp hC)
  rw [Finset.prod_insert hn]
  exact hnum.trans (mul_le_mul_of_nonneg_right
    (by linarith [one_div_le_one_div_of_le pos bound])
    (Finset.prod_nonneg fun _ _ => by positivity))

private def cofactor (i j k l t u : ℕ) : ℕ :=
  1783 ^ i * 1933 ^ j * 240283 ^ k * 58321 ^ l * 117127 ^ t * 131071 ^ u

private theorem checkedCofactors :
    (List.range 2).all (fun i => (List.range 2).all (fun j =>
      (List.range 2).all (fun k => (List.range 2).all (fun l =>
        (List.range 2).all (fun t => (List.range 2).all (fun u =>
          decide (933133 < cofactor i j k l t u ∨ cofactor i j k l t u ∈ cofactors))))))) = true := by
  decide +kernel

private theorem cofactor_mem {i j k l t u : ℕ}
    (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1) (hl : l ≤ 1) (ht : t ≤ 1) (hu : u ≤ 1)
    (hbound : cofactor i j k l t u ≤ 933133) : cofactor i j k l t u ∈ cofactors := by
  have h1 := List.all_eq_true.mp checkedCofactors i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  have h3 := List.all_eq_true.mp h2 k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have h4 := List.all_eq_true.mp h3 l (List.mem_range.mpr (Nat.lt_succ_of_le hl))
  have h5 := List.all_eq_true.mp h4 t (List.mem_range.mpr (Nat.lt_succ_of_le ht))
  have h6 := List.all_eq_true.mp h5 u (List.mem_range.mpr (Nat.lt_succ_of_le hu))
  exact (of_decide_eq_true h6).resolve_left (not_lt_of_ge hbound)

private theorem shape_of_supported_successor {p : ℕ}
    (bound : p < 933133)
    (support : (p + 1).primeFactors ⊆ ({2, 11, 1783, 1933, 240283, 58321, 117127, 131071} : Finset ℕ))
    (squarefree : ∀ q ∈ ({1783, 1933, 240283, 58321, 117127, 131071} : Finset ℕ), ¬ q * q ∣ p + 1) :
    ∃ a ≤ 19, ∃ b ≤ 5, ∃ c ∈ cofactors, 2 ^ a * 11 ^ b * c = p + 1 := by
  let x := p + 1
  have hx : x ≠ 0 := Nat.succ_ne_zero p
  have xbound : x ≤ 933133 := Nat.succ_le_of_lt bound
  let S : Finset ℕ := {2, 11, 1783, 1933, 240283, 58321, 117127, 131071}
  have hprod : ∏ q ∈ S, q ^ x.factorization q = x := by
    calc
      _ = ∏ q ∈ x.primeFactors, q ^ x.factorization q := by
        symm
        apply Finset.prod_subset support
        intro q _ hq
        have hz : x.factorization q = 0 := by
          by_contra hh
          exact hq (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr hh)
        simp [hz]
      _ = x := prod_primeFactors_pow_self hx
  have small (q : ℕ) (hq : q.Prime) (hqS : q ∈ ({1783, 1933, 240283, 58321, 117127, 131071} : Finset ℕ)) :
      x.factorization q ≤ 1 := by
    by_contra! h
    have hd := (hq.pow_dvd_iff_le_factorization hx).mpr h
    exact squarefree q hqS (by simpa only [pow_two] using hd)

  let c := cofactor (x.factorization 1783) (x.factorization 1933)
    (x.factorization 240283) (x.factorization 58321) (x.factorization 117127) (x.factorization 131071)
  have expanded : ∏ q ∈ S, q ^ x.factorization q =
      2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c := by
    dsimp only [S, c, cofactor]
    rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({11, 1783, 1933, 240283, 58321, 117127, 131071} : Finset ℕ)),
        Finset.prod_insert (by decide : (11 : ℕ) ∉ ({1783, 1933, 240283, 58321, 117127, 131071} : Finset ℕ)),
        Finset.prod_insert (by decide : (1783 : ℕ) ∉ ({1933, 240283, 58321, 117127, 131071} : Finset ℕ)),
        Finset.prod_insert (by decide : (1933 : ℕ) ∉ ({240283, 58321, 117127, 131071} : Finset ℕ)),
        Finset.prod_insert (by decide : (240283 : ℕ) ∉ ({58321, 117127, 131071} : Finset ℕ)),
        Finset.prod_insert (by decide : (58321 : ℕ) ∉ ({117127, 131071} : Finset ℕ)),
        Finset.prod_insert (by decide : (117127 : ℕ) ∉ ({131071} : Finset ℕ)),
        Finset.prod_singleton]
    simp only [mul_assoc]
  have form : 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c = x :=
    expanded.symm.trans hprod
  have cb : c ≤ 933133 := calc
    c ≤ 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c :=
      Nat.le_mul_of_pos_left c (by positivity)
    _ = x := form
    _ ≤ 933133 := xbound
  have ha : x.factorization 2 ≤ 19 := factorization_le_of_lt_power hx Nat.prime_two (lt_of_le_of_lt xbound (by decide))
  have hb : x.factorization 11 ≤ 5 := factorization_le_of_lt_power hx (by decide) (lt_of_le_of_lt xbound (by decide))
  exact ⟨x.factorization 2, ha, x.factorization 11, hb,
    c, cofactor_mem (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide))
      (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide)) cb, form⟩

private def compositeCases : List (ℕ × ℕ) := [
  (161050, 2),
  (170103, 3),
  (170367, 3),
  (180223, 229),
  (215742, 2),
  (233283, 3),
  (233892, 2),
  (234253, 433),
  (234255, 3),
  (240282, 2),
  (247423, 11),
  (247807, 7),
  (262141, 11),
  (262143, 3),
  (313807, 13),
  (322101, 3),
  (340207, 7),
  (340735, 5),
  (360447, 3),
  (431485, 5),
  (456447, 3),
  (467785, 5),
  (468507, 3),
  (468511, 257),
  (480565, 5),
  (494847, 3),
  (495615, 3),
  (524283, 3),
  (627615, 3),
  (641530, 2),
  (644203, 7),
  (680415, 3),
  (681471, 3),
  (720895, 5),
  (862971, 3),
  (912895, 5)
]

private def compositeWitness (p : ℕ) : ℕ :=
  (((compositeCases.find? (fun row => row.1 == p)).map Prod.snd).getD 0)

private def verifiedRow (p : ℕ) : Bool :=
  if 160988 ≤ p ∧ p < 933133 ∧ p ≠ 228223 ∧ p ≠ 466567 ∧ p ≠ 524287 then
    let d := compositeWitness p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedA (a : ℕ) : Bool :=
  (List.range 6).all (fun b =>
    cofactors.all (fun c => verifiedRow (2 ^ a * 11 ^ b * c - 1)))

private theorem checked_a_0 : checkedA 0 = true := by decide
private theorem checked_a_1 : checkedA 1 = true := by decide
private theorem checked_a_2 : checkedA 2 = true := by decide
private theorem checked_a_3 : checkedA 3 = true := by decide
private theorem checked_a_4 : checkedA 4 = true := by decide
private theorem checked_a_5 : checkedA 5 = true := by decide
private theorem checked_a_6 : checkedA 6 = true := by decide
private theorem checked_a_7 : checkedA 7 = true := by decide
private theorem checked_a_8 : checkedA 8 = true := by decide
private theorem checked_a_9 : checkedA 9 = true := by decide
private theorem checked_a_10 : checkedA 10 = true := by decide
private theorem checked_a_11 : checkedA 11 = true := by decide
private theorem checked_a_12 : checkedA 12 = true := by decide
private theorem checked_a_13 : checkedA 13 = true := by decide
private theorem checked_a_14 : checkedA 14 = true := by decide
private theorem checked_a_15 : checkedA 15 = true := by decide
private theorem checked_a_16 : checkedA 16 = true := by decide
private theorem checked_a_17 : checkedA 17 = true := by decide

private theorem checked_a_18 : checkedA 18 = true := by decide
private theorem checked_a_19 : checkedA 19 = true := by decide

private theorem checked_rows (a : ℕ) (ha : a ≤ 19) : checkedA a = true := by
  interval_cases a
  · exact checked_a_0
  · exact checked_a_1
  · exact checked_a_2
  · exact checked_a_3
  · exact checked_a_4
  · exact checked_a_5
  · exact checked_a_6
  · exact checked_a_7
  · exact checked_a_8
  · exact checked_a_9
  · exact checked_a_10
  · exact checked_a_11
  · exact checked_a_12
  · exact checked_a_13
  · exact checked_a_14
  · exact checked_a_15
  · exact checked_a_16
  · exact checked_a_17
  · exact checked_a_18
  · exact checked_a_19

private theorem candidate_of_shape {p a b c : ℕ}
    (hp : p.Prime) (hlo : 160988 ≤ p) (hhi : p < 933133)
    (ha : a ≤ 19) (hb : b ≤ 5) (hc : c ∈ cofactors)
    (h : 2 ^ a * 11 ^ b * c = p + 1) :
    p = 228223 ∨ p = 466567 ∨ p = 524287 := by
  by_contra! hne
  have h_a := checked_rows a ha
  unfold checkedA at h_a
  have h_b := List.all_eq_true.mp h_a b (List.mem_range.mpr (Nat.lt_succ_of_le hb))
  have row := List.all_eq_true.mp h_b c hc
  have hsub : 2 ^ a * 11 ^ b * c - 1 = p := by rw [h, Nat.add_sub_cancel]
  rw [hsub] at row
  have positive : 160988 ≤ p ∧ p < 933133 ∧ p ≠ 228223 ∧ p ≠ 466567 ∧ p ≠ 524287 :=
    ⟨hlo, hhi, hne.1, hne.2.1, hne.2.2⟩
  have witness : 1 < compositeWitness p ∧ compositeWitness p < p ∧ compositeWitness p ∣ p :=
    of_decide_eq_true (by
      simpa only [verifiedRow, if_pos positive] using row)
  exact Nat.not_prime_of_dvd_of_lt witness.2.2 witness.1 witness.2.1 hp

private theorem child_lt_of_two_mul_le {q p : ℕ} (hq : 2 ≤ q)
    (h : 2 * q ≤ p + 1) : q < p := by
  omega

/-- With the three required small primes and with 228223 absent, these are the only small additional primes. -/
theorem additional_prime_below_933133_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : expandedCore ⊆ P)
    (h228223 : 228223 ∉ P) :
    ∀ p ∈ P, p ∉ expandedCore → p < 933133 → p = 466567 ∨ p = 524287 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide) (by decide) E hm
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hout hhi
    have upper : p + 1 ≤ 933133 := Nat.succ_le_of_lt hhi
    have hlo := cutoff_of_balance hP E hC hp hout
    have hs : (p + 1).primeFactors ⊆ ({2, 11, 1783, 1933, 240283, 58321, 117127, 131071} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqP, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      by_cases hq2 : q = 2
      · subst q; decide
      by_cases hq11 : q = 11
      · subst q; decide
      have hqIn := F1 q hqP hq2 (Finset.notMem_singleton.mpr hq11) p hp hqd
      have sm := two_mul_le hqP hq2 (hP p hp).1 (hP p hp).2 hqd
      have hqLt : q < p := child_lt_of_two_mul_le hqP.two_le sm
      by_cases hqC : q ∈ expandedCore
      · simp only [expandedCore, core, Finset.mem_insert, Finset.mem_singleton] at hqC
        have uniq (c r : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
            (hr : r ∈ expandedCore) (hdp : c ∣ p + 1) (hdr : c ∣ r + 1) : False :=
          hout ((F3 c hc hc2 (Finset.notMem_singleton.mpr hc11) p hp r (hC hr) hdp hdr) ▸ hr)
        rcases hqC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · exact (hout ((h3 p hp hqd) ▸ (by decide : 5 ∈ expandedCore))).elim
        · exact (h5 p hp hqd).elim
        · exact (uniq 7 223 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · exact (uniq 31 61 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · exact (uniq 43 240283 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · exact (F8 61 hqP (by decide) (by decide) (sixty_one_dvd_seed he) p hp hqd).elim
        · exact (uniq 127 240283 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · exact (uniq 223 1783 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · exact (uniq 241 58321 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · exact (uniq 967 1933 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · decide
        · decide
        · decide
      · rcases ih q hqLt hqIn hqC (hqLt.trans hhi) with rfl | rfl
        · exact ((by decide : ¬ (933134 : ℕ) ≤ 933133) (sm.trans upper)).elim
        · exact ((by decide : ¬ (1048574 : ℕ) ≤ 933133) (sm.trans upper)).elim
    obtain ⟨a, ha, b, hb, c, hc, hshape⟩ := shape_of_supported_successor hhi hs (by
      intro q hq
      have hc : q = 1783 ∨ q = 1933 ∨ q = 240283 ∨ q = 58321 ∨ q = 117127 ∨ q = 131071 :=
        by simpa using hq
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact F6 _ (by norm_num) (by decide) (by decide) p hp)
    rcases candidate_of_shape (hP p hp).1 hlo hhi ha hb hc hshape with rfl | rfl | rfl
    · exact (h228223 hp).elim
    · exact Or.inl rfl
    · exact Or.inr rfl


end OMA.Erdos1052Z11ExtraWithout228223At240283
