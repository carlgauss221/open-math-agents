import Erdos1052Z11Source131071
import Erdos1052Z11CutoffWith58321And862117
import Erdos1052Z11Source5503At862117
import Erdos1052Z11UniqueSource16381
import Erdos1052Z11Source117127With862117

namespace OMA.Erdos1052Z11BothWithout234211

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_mul_le prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11CutoffWith58321And862117 (additional_prime_below_234253_of_balance)
open OMA.Erdos1052Z11Source5503At862117 (source5503_cases_of_balance)
open OMA.Erdos1052Z11UniqueSource16381 (source_ge720763)

set_option maxRecDepth 32768
set_option maxHeartbeats 700000

def core : Finset ℕ :=
  {3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1933, 5323, 5503, 8191, 16381,
    58321, 862117, 117127, 131071}

private def cofactors : List ℕ := [1, 127, 58321, 5323, 676021]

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

private def cofactor (i j k : ℕ) : ℕ :=
  127 ^ i * 58321 ^ j * 5323 ^ k

private theorem checkedCofactors :
    (List.range 2).all (fun i => (List.range 2).all (fun j => (List.range 2).all (fun k =>
      decide (676147 < cofactor i j k ∨ cofactor i j k ∈ cofactors)))) = true := by
  decide +kernel

private theorem cofactor_mem {i j k : ℕ}
    (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1)
    (hbound : cofactor i j k ≤ 676147) : cofactor i j k ∈ cofactors := by
  have h₁ := List.all_eq_true.mp checkedCofactors i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h₂ := List.all_eq_true.mp h₁ j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  have h₃ := List.all_eq_true.mp h₂ k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  exact (of_decide_eq_true h₃).resolve_left (not_lt_of_ge hbound)

private theorem shape_of_supported_successor {p : ℕ}
    (bound : p < 676147)
    (support : (p + 1).primeFactors ⊆ ({2, 11, 127, 58321, 5323} : Finset ℕ))
    (squarefree : ∀ q ∈ ({127, 58321, 5323} : Finset ℕ), ¬ q * q ∣ p + 1) :
    ∃ a ≤ 19, ∃ b ≤ 5, ∃ c ∈ cofactors, 2 ^ a * 11 ^ b * c = p + 1 := by
  let x := p + 1
  have hx : x ≠ 0 := Nat.succ_ne_zero p
  have xbound : x ≤ 676147 := Nat.succ_le_of_lt bound
  let S : Finset ℕ := {2, 11, 127, 58321, 5323}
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
  have small (q : ℕ) (hq : q.Prime) (hqS : q ∈ ({127, 58321, 5323} : Finset ℕ)) :
      x.factorization q ≤ 1 := by
    by_contra! h
    have hd := (hq.pow_dvd_iff_le_factorization hx).mpr h
    exact squarefree q hqS (by simpa only [pow_two] using hd)
  let c := cofactor (x.factorization 127) (x.factorization 58321) (x.factorization 5323)
  have expanded : ∏ q ∈ S, q ^ x.factorization q =
      2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c := by
    dsimp only [S, c, cofactor]
    rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({11, 127, 58321, 5323} : Finset ℕ)),
        Finset.prod_insert (by decide : (11 : ℕ) ∉ ({127, 58321, 5323} : Finset ℕ)),
        Finset.prod_insert (by decide : (127 : ℕ) ∉ ({58321, 5323} : Finset ℕ)),
        Finset.prod_insert (by decide : (58321 : ℕ) ∉ ({5323} : Finset ℕ)),
        Finset.prod_singleton]
    simp only [mul_assoc]
  have form : 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c = x :=
    expanded.symm.trans hprod
  have cb : c ≤ 676147 := calc
    c ≤ 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c :=
      Nat.le_mul_of_pos_left c (by positivity)
    _ = x := form
    _ ≤ 676147 := xbound
  have ha : x.factorization 2 ≤ 19 :=
    factorization_le_of_lt_power hx Nat.prime_two (lt_of_le_of_lt xbound (by decide))
  have hb : x.factorization 11 ≤ 5 :=
    factorization_le_of_lt_power hx (by decide) (lt_of_le_of_lt xbound (by decide))
  exact ⟨x.factorization 2, ha, x.factorization 11, hb, c,
    cofactor_mem (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide))
      (small _ (by norm_num) (by decide)) cb, form⟩

private def compositeCases : List (ℕ × ℕ) := [
  (234255, 3),
  (245871, 3),
  (247807, 7),
  (260095, 5),
  (262143, 3),
  (322101, 3),
  (338073, 3),
  (340671, 3),
  (340735, 5),
  (357631, 43),
  (360447, 3),
  (468423, 3),
  (468511, 257),
  (491743, 7),
  (495615, 3),
  (520191, 3),
  (641530, 2),
  (644082, 2),
  (644203, 7),
  (676020, 2)
]

private def compositeWitness (p : ℕ) : ℕ :=
  (((compositeCases.find? (fun row => row.1 == p)).map Prod.snd).getD 0)

private def verifiedRow (p : ℕ) : Bool :=
  if 234253 ≤ p ∧ p < 676147 ∧ p ≠ 466567 ∧ p ≠ 524287 then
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
    (hp : p.Prime) (hlo : 234253 ≤ p) (hhi : p < 676147)
    (ha : a ≤ 19) (hb : b ≤ 5) (hc : c ∈ cofactors)
    (h : 2 ^ a * 11 ^ b * c = p + 1) :
    p = 466567 ∨ p = 524287 := by
  by_contra! hne
  have h_a := checked_rows a ha
  unfold checkedA at h_a
  have h_b := List.all_eq_true.mp h_a b (List.mem_range.mpr (Nat.lt_succ_of_le hb))
  have row := List.all_eq_true.mp h_b c hc
  have hsub : 2 ^ a * 11 ^ b * c - 1 = p := by rw [h, Nat.add_sub_cancel]
  rw [hsub] at row
  have positive : 234253 ≤ p ∧ p < 676147 ∧ p ≠ 466567 ∧ p ≠ 524287 :=
    ⟨hlo, hhi, hne.1, hne.2⟩
  have witness : 1 < compositeWitness p ∧ compositeWitness p < p ∧ compositeWitness p ∣ p :=
    of_decide_eq_true (by
      simpa only [verifiedRow, if_pos positive] using row)
  exact Nat.not_prime_of_dvd_of_lt witness.2.2 witness.1 witness.2.1 hp

/-- Every simple prime outside the complete core below 676147
has one of the two certified forms. -/
theorem additional_below_676147_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) (hn234211 : 234211 ∉ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ core)
    (hhi : p < 676147) :
    p = 466567 ∨ p = 524287 := by
  revert hp hout hhi
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hout hhi
    have hlo : 234253 ≤ p := by
      by_contra! hsmall
      have hsub : OMA.Erdos1052Z11CutoffWith58321And862117.core ⊆ core := by decide
      have hPrev : OMA.Erdos1052Z11CutoffWith58321And862117.core ⊆ P := hsub.trans hC
      rcases additional_prime_below_234253_of_balance hP E hm he hPrev p hp
          (fun h => hout (hsub h)) hsmall with rfl | rfl | rfl
      · exact hout (by decide)
      · exact hout (by decide)
      · exact hn234211 hp
    have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
      fun c hc hd => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))
    obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
    obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide) (by decide) E hm
    have hs : (p + 1).primeFactors ⊆ ({2, 11, 127, 58321, 5323} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqP, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      by_cases hq2 : q = 2
      · subst q; decide
      by_cases hq11 : q = 11
      · subst q; decide
      have hqIn := F1 q hqP hq2 (Finset.notMem_singleton.mpr hq11) p hp hqd
      have sm := two_mul_le hqP hq2 (hP p hp).1 (hP p hp).2 hqd
      have hq2le := hqP.two_le
      have hqLt : q < p := by omega
      have hqC : q ∈ core := by
        by_contra hnq
        rcases ih q hqLt hqIn hnq (hqLt.trans hhi) with rfl | rfl <;> omega
      have uniq (c r : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
          (hr : r ∈ core) (hdp : c ∣ p + 1) (hdr : c ∣ r + 1) : False :=
        hout ((F3 c hc hc2 (Finset.notMem_singleton.mpr hc11) p hp r (hC hr) hdp hdr) ▸ hr)
      simp only [core, Finset.mem_insert, Finset.mem_singleton] at hqC
      rcases hqC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · rcases source5503_cases_of_balance hP hm he (hC (by decide)) (hC (by decide))
          (hC (by decide)) E hp hqd with heq | hfar <;> omega
      · exact (uniq 8191 16381 hqP (by decide) (by decide) (by decide) hqd (by decide)).elim
      · have hfar := source_ge720763 hP hm he E (hC (by decide)) hp hqd
        omega
      · decide
      · omega
      · obtain ⟨r, hr, _⟩ :=
          OMA.Erdos1052Z11Source117127With862117.source_cases_of_balance hP hm he E
            (hC (by decide)) (hC (by decide)) (hC (by decide))
            (hC (by decide)) (hC (by decide)) (hC (by decide))
        have heq := F3 117127 hqP (by decide) (by decide) p hp r hr.1 hqd hr.2.1
        rcases hr.2.2 with hr' | hr' <;> omega
      · rcases OMA.Erdos1052Z11Source131071.source131071_cases_of_balance hP hm he E
          (hC (by decide)) (hC (by decide)) (hC (by decide))
          (hC (by decide)) (hC (by decide)) hp hqd with heq | ⟨heq, _, _⟩ | heq | hfar <;> omega
    obtain ⟨a, ha, b, hb, c, hc, hshape⟩ := shape_of_supported_successor hhi hs (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;>
        exact F6 _ (hP _ (hC (by decide))).1 (by decide) (by decide) p hp)
    exact candidate_of_shape (hP p hp).1 hlo hhi ha hb hc hshape

end OMA.Erdos1052Z11BothWithout234211
