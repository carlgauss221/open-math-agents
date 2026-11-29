import Erdos1052H2Z229

namespace OMA.Erdos1052Z11CutoffWith58321And862117

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_mul_le prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (lower_kill setup5)

set_option maxRecDepth 32768
set_option maxHeartbeats 700000

def core : Finset ℕ :=
  {3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1933, 5323, 5503, 8191, 16381, 58321, 862117}

private def cofactors : List ℕ := [1, 127, 5323, 5503, 16381, 58321]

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
    (hC : core ⊆ P) {p : ℕ} (hp : p ∈ P) (hn : p ∉ core) :
    29936 ≤ p := by
  by_contra! h
  have pos : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
  have bound : (p : ℚ) ≤ 29935 := by exact_mod_cast (Nat.le_of_lt_succ h)
  have hnum : (2 : ℚ) ≤ (1 + 1 / 29935) * ∏ q ∈ core, (1 + 1 / (q : ℚ)) := by
    decide +kernel
  apply lower_kill hP (by decide : Nat.Prime 11) E (Finset.insert_subset hp hC)
  rw [Finset.prod_insert hn]
  exact hnum.trans (mul_le_mul_of_nonneg_right
    (by linarith [one_div_le_one_div_of_le pos bound])
    (Finset.prod_nonneg fun _ _ => by positivity))

private def cofactor (i j k l t : ℕ) : ℕ :=
  127 ^ i * 5323 ^ j * 5503 ^ k * 16381 ^ l * 58321 ^ t

private theorem checkedCofactors :
    (List.range 2).all (fun i => (List.range 2).all (fun j =>
      (List.range 2).all (fun k => (List.range 2).all (fun l => (List.range 2).all (fun t =>
        decide (234253 < cofactor i j k l t ∨ cofactor i j k l t ∈ cofactors)))))) = true := by
  decide +kernel

private theorem cofactor_mem {i j k l t : ℕ}
    (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1) (hl : l ≤ 1) (ht : t ≤ 1)
    (hbound : cofactor i j k l t ≤ 234253) : cofactor i j k l t ∈ cofactors := by
  have h₁ := List.all_eq_true.mp checkedCofactors i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h₂ := List.all_eq_true.mp h₁ j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  have h₃ := List.all_eq_true.mp h₂ k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have h₄ := List.all_eq_true.mp h₃ l (List.mem_range.mpr (Nat.lt_succ_of_le hl))
  have h₅ := List.all_eq_true.mp h₄ t (List.mem_range.mpr (Nat.lt_succ_of_le ht))
  exact (of_decide_eq_true h₅).resolve_left (not_lt_of_ge hbound)

private theorem shape_of_supported_successor {p : ℕ}
    (bound : p < 234253)
    (support : (p + 1).primeFactors ⊆ ({2, 11, 127, 5323, 5503, 16381, 58321} : Finset ℕ))
    (squarefree : ∀ q ∈ ({127, 5323, 5503, 16381, 58321} : Finset ℕ), ¬ q * q ∣ p + 1) :
    ∃ a ≤ 17, ∃ b ≤ 5, ∃ c ∈ cofactors, 2 ^ a * 11 ^ b * c = p + 1 := by
  let x := p + 1
  have hx : x ≠ 0 := Nat.succ_ne_zero p
  have xbound : x ≤ 234253 := Nat.succ_le_of_lt bound
  let S : Finset ℕ := {2, 11, 127, 5323, 5503, 16381, 58321}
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
  have small (q : ℕ) (hq : q.Prime) (hqS : q ∈ ({127, 5323, 5503, 16381, 58321} : Finset ℕ)) :
      x.factorization q ≤ 1 := by
    by_contra! h
    have hd := (hq.pow_dvd_iff_le_factorization hx).mpr h
    exact squarefree q hqS (by simpa only [pow_two] using hd)

  let c := cofactor (x.factorization 127) (x.factorization 5323)
    (x.factorization 5503) (x.factorization 16381) (x.factorization 58321)
  have expanded : ∏ q ∈ S, q ^ x.factorization q =
      2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c := by
    dsimp only [S, c, cofactor]
    rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({11, 127, 5323, 5503, 16381, 58321} : Finset ℕ)),
        Finset.prod_insert (by decide : (11 : ℕ) ∉ ({127, 5323, 5503, 16381, 58321} : Finset ℕ)),
        Finset.prod_insert (by decide : (127 : ℕ) ∉ ({5323, 5503, 16381, 58321} : Finset ℕ)),
        Finset.prod_insert (by decide : (5323 : ℕ) ∉ ({5503, 16381, 58321} : Finset ℕ)),
        Finset.prod_insert (by decide : (5503 : ℕ) ∉ ({16381, 58321} : Finset ℕ)),
        Finset.prod_insert (by decide : (16381 : ℕ) ∉ ({58321} : Finset ℕ)),
        Finset.prod_singleton]
    simp only [mul_assoc]
  have form : 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c = x :=
    expanded.symm.trans hprod
  have cb : c ≤ 234253 := calc
    c ≤ 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c :=
      Nat.le_mul_of_pos_left c (by positivity)
    _ = x := form
    _ ≤ 234253 := xbound
  have ha : x.factorization 2 ≤ 17 := factorization_le_of_lt_power hx Nat.prime_two (lt_of_le_of_lt xbound (by decide))
  have hb : x.factorization 11 ≤ 5 := factorization_le_of_lt_power hx (by decide) (lt_of_le_of_lt xbound (by decide))
  exact ⟨x.factorization 2, ha, x.factorization 11, hb,
    c, cofactor_mem (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide))
      (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide)) cb, form⟩

private def compositeCases : List (ℕ × ℕ) := [
  (30733, 73),
  (30975, 3),
  (32511, 3),
  (32761, 181),
  (32767, 7),
  (42583, 97),
  (42591, 3),
  (44023, 7),
  (44703, 3),
  (45055, 5),
  (58320, 2),
  (58552, 2),
  (58563, 3),
  (60532, 2),
  (61467, 3),
  (61951, 41),
  (65023, 7),
  (65523, 3),
  (65535, 3),
  (85167, 3),
  (85183, 7),
  (88047, 3),
  (89407, 29),
  (90111, 3),
  (116641, 7),
  (117105, 3),
  (121065, 3),
  (122935, 5),
  (123903, 3),
  (130047, 3),
  (131047, 7),
  (161050, 2),
  (169036, 2),
  (170335, 5),
  (170367, 3),
  (176095, 5),
  (178815, 3),
  (180190, 2),
  (180223, 229),
  (233283, 3)
]

private def compositeWitness (p : ℕ) : ℕ :=
  (((compositeCases.find? (fun row => row.1 == p)).map Prod.snd).getD 0)

private def verifiedRow (p : ℕ) : Bool :=
  if 29936 ≤ p ∧ p < 234253 ∧ p ≠ 117127 ∧ p ≠ 131071 ∧ p ≠ 234211 then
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

private theorem checked_rows (a : ℕ) (ha : a ≤ 17) : checkedA a = true := by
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

private theorem candidate_of_shape {p a b c : ℕ}
    (hp : p.Prime) (hlo : 29936 ≤ p) (hhi : p < 234253)
    (ha : a ≤ 17) (hb : b ≤ 5) (hc : c ∈ cofactors)
    (h : 2 ^ a * 11 ^ b * c = p + 1) :
    p = 117127 ∨ p = 131071 ∨ p = 234211 := by
  by_contra! hne
  have h_a := checked_rows a ha
  unfold checkedA at h_a
  have h_b := List.all_eq_true.mp h_a b (List.mem_range.mpr (Nat.lt_succ_of_le hb))
  have row := List.all_eq_true.mp h_b c hc
  have hsub : 2 ^ a * 11 ^ b * c - 1 = p := by rw [h, Nat.add_sub_cancel]
  rw [hsub] at row
  have positive : 29936 ≤ p ∧ p < 234253 ∧ p ≠ 117127 ∧ p ≠ 131071 ∧ p ≠ 234211 :=
    ⟨hlo, hhi, hne.1, hne.2.1, hne.2.2⟩
  have witness : 1 < compositeWitness p ∧ compositeWitness p < p ∧ compositeWitness p ∣ p :=
    of_decide_eq_true (by
      simpa only [verifiedRow, if_pos positive] using row)
  exact Nat.not_prime_of_dvd_of_lt witness.2.2 witness.1 witness.2.1 hp

private theorem child_lt_of_two_mul_le {q p : ℕ} (hq : 2 ≤ q)
    (h : 2 * q ≤ p + 1) : q < p := by
  omega

/-- With 58321 and 862117 in the given core, only three additional simple
primes can lie below 234253. -/
theorem additional_prime_below_234253_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) :
    ∀ p ∈ P, p ∉ core → p < 234253 → p = 117127 ∨ p = 131071 ∨ p = 234211 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide) (by decide) E hm
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hout hhi
    have upper : p + 1 ≤ 234253 := Nat.succ_le_of_lt hhi
    have hlo := cutoff_of_balance hP E hC hp hout
    have hs : (p + 1).primeFactors ⊆ ({2, 11, 127, 5323, 5503, 16381, 58321} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqP, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      by_cases hq2 : q = 2
      · subst q; decide
      by_cases hq11 : q = 11
      · subst q; decide
      have hqIn := F1 q hqP hq2 (Finset.notMem_singleton.mpr hq11) p hp hqd
      have sm := two_mul_le hqP hq2 (hP p hp).1 (hP p hp).2 hqd
      have hqLt : q < p := child_lt_of_two_mul_le hqP.two_le sm
      by_cases hqC : q ∈ core
      · have hd : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 43 ∨ q = 61 ∨ q = 127 ∨ q = 223 ∨
          q = 241 ∨ q = 967 ∨ q = 1933 ∨ q = 5323 ∨ q = 5503 ∨ q = 8191 ∨
          q = 16381 ∨ q = 58321 ∨ q = 862117 := by
          simpa only [core, Finset.mem_insert, Finset.mem_singleton] using hqC
        have uniq (c r : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
            (hr : r ∈ core) (hdp : c ∣ p + 1) (hdr : c ∣ r + 1) : False :=
          hout ((F3 c hc hc2 (Finset.notMem_singleton.mpr hc11) p hp r (hC hr) hdp hdr) ▸ hr)
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hout ((h3 p hp hqd) ▸ (by decide : 5 ∈ core))).elim
        · exact (h5 p hp hqd).elim
        · exact (uniq 7 223 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · exact (uniq 31 61 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · exact (uniq 43 5503 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · exact (F8 61 hqP (by decide) (by decide) (sixty_one_dvd_seed he) p hp hqd).elim
        · decide
        · exact (uniq 223 862117 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · exact (uniq 241 58321 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · exact (uniq 967 1933 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · exact (uniq 1933 862117 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · decide
        · decide
        · exact (uniq 8191 16381 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
        · decide
        · decide
        · exact ((by decide : ¬ (1724234 : ℕ) ≤ 234253) (sm.trans upper)).elim
      · rcases ih q hqLt hqIn hqC (hqLt.trans hhi) with rfl | rfl | rfl
        · exact ((by decide : ¬ (234254 : ℕ) ≤ 234253) (sm.trans upper)).elim
        · exact ((by decide : ¬ (262142 : ℕ) ≤ 234253) (sm.trans upper)).elim
        · exact ((by decide : ¬ (468422 : ℕ) ≤ 234253) (sm.trans upper)).elim
    obtain ⟨a, ha, b, hb, c, hc, hshape⟩ := shape_of_supported_successor hhi hs (by
      intro q hq
      have hc : q = 127 ∨ q = 5323 ∨ q = 5503 ∨ q = 16381 ∨ q = 58321 := by simpa using hq
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact F6 _ (by norm_num) (by decide) (by decide) p hp)
    exact candidate_of_shape (hP p hp).1 hlo hhi ha hb hc hshape

/-- All simple primes outside the expanded core are at least 117127. -/
theorem additional_prime_ge_117127_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ core) : 117127 ≤ p := by
  by_cases hhi : p < 234253
  · rcases additional_prime_below_234253_of_balance hP E hm he hC p hp hout hhi with
      rfl | rfl | rfl <;> decide
  · exact (by decide : 117127 ≤ 234253).trans (Nat.le_of_not_lt hhi)

end OMA.Erdos1052Z11CutoffWith58321And862117
