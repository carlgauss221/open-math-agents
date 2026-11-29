import Erdos1052Z11ValuationWith240283
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source117127At240283

open scoped BigOperators
open private two_dvd_succ from Erdos1052Z11UniqueSource862117
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 lower_kill)
open OMA.Erdos1052Z11ValuationWith240283 (core)

set_option maxRecDepth 32768
set_option maxHeartbeats 700000

private def cofactors : List ℕ := [1, 241, 1783, 1933, 58321]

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
    25300 ≤ p := by
  by_contra! h
  have pos : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
  have bound : (p : ℚ) ≤ 25299 := by exact_mod_cast (Nat.le_of_lt_succ h)
  have hnum : (2 : ℚ) ≤ (1 + 1 / 25299) * ∏ q ∈ core, (1 + 1 / (q : ℚ)) := by
    decide +kernel
  apply lower_kill hP (by decide : Nat.Prime 11) E (Finset.insert_subset hp hC)
  rw [Finset.prod_insert hn]
  exact hnum.trans (mul_le_mul_of_nonneg_right
    (by linarith [one_div_le_one_div_of_le pos bound])
    (Finset.prod_nonneg fun _ _ => by positivity))

private def cofactor (i j k l : ℕ) : ℕ := 241 ^ i * 1783 ^ j * 1933 ^ k * 58321 ^ l

private theorem checkedCofactors :
    (List.range 2).all (fun i => (List.range 2).all (fun j =>
      (List.range 2).all (fun k => (List.range 2).all (fun l =>
        decide (228223 < cofactor i j k l ∨ cofactor i j k l ∈ cofactors))))) = true := by
  decide +kernel

private theorem cofactor_mem {i j k l : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1)
    (hl : l ≤ 1) (hbound : cofactor i j k l ≤ 228223) :
    cofactor i j k l ∈ cofactors := by
  have h₁ := List.all_eq_true.mp checkedCofactors i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h₂ := List.all_eq_true.mp h₁ j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  have h₃ := List.all_eq_true.mp h₂ k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have h₄ := List.all_eq_true.mp h₃ l (List.mem_range.mpr (Nat.lt_succ_of_le hl))
  exact (of_decide_eq_true h₄).resolve_left (not_lt_of_ge hbound)

private theorem shape_of_supported_successor {p : ℕ}
    (bound : p < 228223)
    (support : (p + 1).primeFactors ⊆ ({2, 11, 241, 1783, 1933, 58321} : Finset ℕ))
    (squarefree : ∀ q ∈ ({241, 1783, 1933, 58321} : Finset ℕ), ¬ q * q ∣ p + 1) :
    ∃ a ≤ 17, ∃ b ≤ 5, ∃ c ∈ cofactors, 2 ^ a * 11 ^ b * c = p + 1 := by
  let x := p + 1
  have hx : x ≠ 0 := by dsimp [x]; omega
  have xbound : x ≤ 228223 := by dsimp [x]; omega
  let S : Finset ℕ := {2, 11, 241, 1783, 1933, 58321}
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
  have small (q : ℕ) (hq : q.Prime) (hqS : q ∈ ({241, 1783, 1933, 58321} : Finset ℕ)) :
      x.factorization q ≤ 1 := by
    by_contra! h
    have hd := (hq.pow_dvd_iff_le_factorization hx).mpr h
    exact squarefree q hqS (by simpa only [pow_two] using hd)

  let c := cofactor (x.factorization 241) (x.factorization 1783)
    (x.factorization 1933) (x.factorization 58321)
  have expanded : ∏ q ∈ S, q ^ x.factorization q =
      2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c := by
    dsimp only [S, c, cofactor]
    rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({11, 241, 1783, 1933, 58321} : Finset ℕ)),
        Finset.prod_insert (by decide : (11 : ℕ) ∉ ({241, 1783, 1933, 58321} : Finset ℕ)),
        Finset.prod_insert (by decide : (241 : ℕ) ∉ ({1783, 1933, 58321} : Finset ℕ)),
        Finset.prod_insert (by decide : (1783 : ℕ) ∉ ({1933, 58321} : Finset ℕ)),
        Finset.prod_insert (by decide : (1933 : ℕ) ∉ ({58321} : Finset ℕ)),
        Finset.prod_singleton]
    simp only [mul_assoc]
  have form : 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c = x :=
    expanded.symm.trans hprod
  have cb : c ≤ 228223 := calc
    c ≤ 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c :=
      Nat.le_mul_of_pos_left c (by positivity)
    _ = x := form
    _ ≤ 228223 := xbound
  have ha : x.factorization 2 ≤ 17 := factorization_le_of_lt_power hx Nat.prime_two (lt_of_le_of_lt xbound (by decide))
  have hb : x.factorization 11 ≤ 5 := factorization_le_of_lt_power hx (by decide) (lt_of_le_of_lt xbound (by decide))
  exact ⟨x.factorization 2, ha, x.factorization 11, hb,
    c, cofactor_mem (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide))
      (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide)) cb, form⟩

private def compositeRows : List (ℕ × ℕ) := [
  (234253, 433),
  (468507, 3),
  (937015, 5),
  (1874031, 3),
  (2576793, 3),
  (3748063, 11),
  (5153587, 23),
  (7496127, 3),
  (10307175, 3),
  (14992255, 5),
  (20614351, 229),
  (28344733, 241),
  (29984511, 3),
  (41228703, 3),
  (56455213, 19),
  (56689467, 3),
  (59969023, 53),
  (112910427, 3),
  (113378935, 5),
  (119938047, 3),
  (164914815, 3),
  (225820855, 5),
  (226757871, 3),
  (239876095, 5),
  (311792073, 3),
  (329829631, 17),
  (417674881, 13),
  (451641711, 3),
  (453515743, 17321),
  (479752191, 3),
  (621007353, 3),
  (623584147, 2579),
  (659659263, 3),
  (835349763, 3),
  (903283423, 7),
  (905625963, 3),
  (907031487, 3),
  (959504383, 16871),
  (1242014707, 13217),
  (1247168295, 3),
  (1319318527, 2551),
  (1670699527, 7),
  (1806566847, 3),
  (1811251927, 17),
  (1814062975, 5),
  (1919008767, 3),
  (2484029415, 3),
  (2494336591, 23),
  (2638637055, 3),
  (3341399055, 3),
  (3613133695, 5),
  (3622503855, 3),
  (3628125951, 3),
  (3838017535, 5),
  (4594423701, 3),
  (4968058831, 449),
  (4980942801, 3),
  (4988673183, 3),
  (5277274111, 19)
]

private def properFactor (p : ℕ) : ℕ :=
  (((compositeRows.find? (fun row => row.1 == p)).map Prod.snd).getD 0)

private def checkedCase (k : ℕ) : Bool :=
  let p := 234254 * k - 1
  if k < 25300 ∧ p ≠ 82457407 ∧ p ≠ 452812981 ∧ p ≠ 3429712813 then
    let d := properFactor p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedA (a : ℕ) : Bool :=
  (List.range 6).all (fun b => cofactors.all (fun c => checkedCase (2 ^ a * 11 ^ b * c)))

private theorem checkedA_0 : checkedA 0 = true := by decide
private theorem checkedA_1 : checkedA 1 = true := by decide
private theorem checkedA_2 : checkedA 2 = true := by decide
private theorem checkedA_3 : checkedA 3 = true := by decide
private theorem checkedA_4 : checkedA 4 = true := by decide
private theorem checkedA_5 : checkedA 5 = true := by decide
private theorem checkedA_6 : checkedA 6 = true := by decide
private theorem checkedA_7 : checkedA 7 = true := by decide
private theorem checkedA_8 : checkedA 8 = true := by decide
private theorem checkedA_9 : checkedA 9 = true := by decide
private theorem checkedA_10 : checkedA 10 = true := by decide
private theorem checkedA_11 : checkedA 11 = true := by decide
private theorem checkedA_12 : checkedA 12 = true := by decide
private theorem checkedA_13 : checkedA 13 = true := by decide
private theorem checkedA_14 : checkedA 14 = true := by decide
private theorem checkedA_15 : checkedA 15 = true := by decide
private theorem checkedA_16 : checkedA 16 = true := by decide
private theorem checkedA_17 : checkedA 17 = true := by decide

private theorem checked_cases (a : ℕ) (ha : a ≤ 17) : checkedA a = true := by
  interval_cases a
  · exact checkedA_0
  · exact checkedA_1
  · exact checkedA_2
  · exact checkedA_3
  · exact checkedA_4
  · exact checkedA_5
  · exact checkedA_6
  · exact checkedA_7
  · exact checkedA_8
  · exact checkedA_9
  · exact checkedA_10
  · exact checkedA_11
  · exact checkedA_12
  · exact checkedA_13
  · exact checkedA_14
  · exact checkedA_15
  · exact checkedA_16
  · exact checkedA_17

private theorem prime_source_of_shape {p k a b c : ℕ}
    (hp : p.Prime) (hpk : p + 1 = 234254 * k) (hk : k < 25300)
    (ha : a ≤ 17) (hb : b ≤ 5) (hc : c ∈ cofactors)
    (hshape : 2 ^ a * 11 ^ b * c = k) :
    p = 82457407 ∨ p = 452812981 ∨ p = 3429712813 := by
  by_contra! hne
  have h_a := checked_cases a ha
  unfold checkedA at h_a
  have h_b := List.all_eq_true.mp h_a b (List.mem_range.mpr (Nat.lt_succ_of_le hb))
  have row := List.all_eq_true.mp h_b c hc
  rw [hshape] at row
  have hpeq : 234254 * k - 1 = p := by simp only [← hpk, Nat.add_sub_cancel]
  have hcond : k < 25300 ∧ p ≠ 82457407 ∧ p ≠ 452812981 ∧ p ≠ 3429712813 :=
    ⟨hk, hne.1, hne.2.1, hne.2.2⟩
  have hw : 1 < properFactor p ∧ properFactor p < p ∧ properFactor p ∣ p :=
    of_decide_eq_true (by simpa only [checkedCase, hpeq, if_pos hcond] using row)
  exact Nat.not_prime_of_dvd_of_lt hw.2.2 hw.1 hw.2.1 hp

/-- All small sources of 117127 in the core with 1783 and 240283. -/
theorem source_117127_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hp : p ∈ P) (hsrc : 117127 ∣ p + 1) :
    p = 82457407 ∨ p = 452812981 ∨ p = 3429712813 ∨ 5926626199 ≤ p := by
  by_cases hlarge : 5926626199 ≤ p
  · exact Or.inr (Or.inr (Or.inr hlarge))
  have hK : ∀ r : ℕ, r.Prime → r ∣ 11 ^ e → r ∈ ({11} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by decide : (11 : ℕ).Prime)).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5no, h3source⟩ := setup5 hP (by decide) (by decide) E hm
  have h2 := two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  obtain ⟨k, hk⟩ := (by decide : Nat.Coprime 2 117127).mul_dvd_of_dvd_of_dvd h2 hsrc
  change p + 1 = 234254 * k at hk
  have kpos : 0 < k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hk
  have kbound : k < 25300 := by
    by_contra! h
    have hb : 5926626200 ≤ 234254 * k := Nat.mul_le_mul_left 234254 h
    rw [← hk] at hb
    exact (by decide : ¬ 5926626200 ≤ 5926626199)
      (hb.trans (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlarge)))
  have hpOut : p ∉ core := by
    intro hc
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> norm_num at hsrc
  have into_successor {d : ℕ} (hd : d ∣ k) : d ∣ p + 1 := by
    rw [hk]
    exact hd.trans (dvd_mul_left k 234254)
  have uniq (r t : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr11 : r ≠ 11)
      (ht : t ∈ core) (hrp : r ∣ p + 1) (hrt : r ∣ t + 1) : False :=
    hpOut ((F3 r hr hr2 (Finset.notMem_singleton.mpr hr11) p hp t (hC ht) hrp hrt) ▸ ht)
  have support : k.primeFactors ⊆ ({2, 11, 241, 1783, 1933, 58321} : Finset ℕ) := by
    intro r hr
    obtain ⟨hrPr, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    by_cases hr2 : r = 2
    · subst r; decide
    by_cases hr11 : r = 11
    · subst r; decide
    have hrle := Nat.le_of_dvd kpos hrd
    have hrd' := into_successor hrd
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr11) p hp hrd'
    have hrC : r ∈ core := by
      by_contra hOut
      have hlo := cutoff_of_balance hP E hC hrP hOut
      exact (not_le_of_gt kbound) (hlo.trans hrle)
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hrC
    rcases hrC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact (hpOut ((h3source p hp hrd') ▸ (by decide : 5 ∈ core))).elim
    · exact (h5no p hp hrd').elim
    · exact (uniq 7 223 (by decide) (by decide) (by decide) (by decide) hrd' (by decide)).elim
    · exact (uniq 31 61 (by decide) (by decide) (by decide) (by decide) hrd' (by decide)).elim
    · exact (uniq 43 240283 (by decide) (by decide) (by decide) (by decide) hrd' (by decide)).elim
    · exact (F8 61 (by decide) (by decide) (by decide) (sixty_one_dvd_seed he) p hp hrd').elim
    · exact (uniq 127 240283 (by decide) (by decide) (by decide) (by decide) hrd' (by decide)).elim
    · exact (uniq 223 1783 (by decide) (by decide) (by decide) (by decide) hrd' (by decide)).elim
    · decide
    · exact (uniq 967 1933 (by decide) (by decide) (by decide) (by decide) hrd' (by decide)).elim
    · decide
    · decide
    · exact ((not_le_of_gt kbound) ((by decide : 25300 ≤ 240283).trans (Nat.le_of_dvd kpos hrd))).elim
  have squarefree : ∀ r ∈ ({241, 1783, 1933, 58321} : Finset ℕ), ¬ r * r ∣ k := by
    intro r hr hd
    have cases : r = 241 ∨ r = 1783 ∨ r = 1933 ∨ r = 58321 := by simpa using hr
    rcases cases with rfl | rfl | rfl | rfl <;>
      exact F6 _ (by norm_num) (by decide) (by decide) p hp (into_successor hd)
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel kpos
  obtain ⟨a, ha, b, hb, c, hc, hshape⟩ := shape_of_supported_successor (p := k - 1)
    (lt_of_le_of_lt (Nat.sub_le k 1) (kbound.trans (by decide))) (by simpa only [hk'] using support) (by simpa only [hk'] using squarefree)
  have hshape' : 2 ^ a * 11 ^ b * c = k := by simpa only [hk'] using hshape
  rcases prime_source_of_shape (hP p hp).1 hk kbound ha hb hc hshape' with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

end OMA.Erdos1052Z11Source117127At240283
