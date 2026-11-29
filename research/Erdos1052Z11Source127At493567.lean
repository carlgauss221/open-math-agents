import Erdos1052Z11Source493567With9811
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Source127At493567

open scoped BigOperators
open OMA.Erdos1052Z11CutoffWith9811 (core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private factorization_le_of_lt_power sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private two_dvd_succ from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

private def cofactors : List ℕ := [1, 5323, 5503, 8191, 9811]

private def oddProduct (a b c d : ℕ) : ℕ :=
  5323 ^ a * 5503 ^ b * 8191 ^ c * 9811 ^ d

private theorem checkedCofactors : ∀ a b c d : Fin 2,
    10647 < oddProduct a b c d ∨ oddProduct a b c d ∈ cofactors := by decide +kernel

private theorem cofactor_mem {a b c d : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hd : d ≤ 1) (hbound : oddProduct a b c d ≤ 10647) :
    oddProduct a b c d ∈ cofactors :=
  (checkedCofactors ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩
    ⟨d, by omega⟩).resolve_left (not_lt_of_ge hbound)

private theorem shape_of_supported_successor {p : ℕ}
    (bound : p < 10647)
    (support : (p + 1).primeFactors ⊆ ({2, 11, 5323, 5503, 8191, 9811} : Finset ℕ))
    (squarefree : ∀ q ∈ ({5323, 5503, 8191, 9811} : Finset ℕ), ¬ q * q ∣ p + 1) :
    ∃ a ≤ 13, ∃ b ≤ 3, ∃ c ∈ cofactors, 2 ^ a * 11 ^ b * c = p + 1 := by
  let x := p + 1
  have hx : x ≠ 0 := Nat.succ_ne_zero p
  have xbound : x ≤ 10647 := Nat.succ_le_of_lt bound
  let S : Finset ℕ := {2, 11, 5323, 5503, 8191, 9811}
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
  have small (q : ℕ) (hq : q.Prime) (hqS : q ∈ ({5323, 5503, 8191, 9811} : Finset ℕ)) :
      x.factorization q ≤ 1 := by
    by_contra! h
    have hd := (hq.pow_dvd_iff_le_factorization hx).mpr h
    exact squarefree q hqS (by simpa only [pow_two] using hd)
  let c := oddProduct (x.factorization 5323) (x.factorization 5503)
    (x.factorization 8191) (x.factorization 9811)
  have expanded : ∏ q ∈ S, q ^ x.factorization q =
      2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c := by
    dsimp only [S, c, oddProduct]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [mul_assoc]
  have form : 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c = x :=
    expanded.symm.trans hprod
  have cb : c ≤ 10647 := calc
    c ≤ 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c :=
      Nat.le_mul_of_pos_left c (by positivity)
    _ = x := form
    _ ≤ 10647 := xbound
  have ha : x.factorization 2 ≤ 13 :=
    factorization_le_of_lt_power (Nat.pos_of_ne_zero hx) Nat.prime_two
      (lt_of_le_of_lt xbound (by decide))
  have hb : x.factorization 11 ≤ 3 :=
    factorization_le_of_lt_power (Nat.pos_of_ne_zero hx) (by decide)
      (lt_of_le_of_lt xbound (by decide))
  exact ⟨x.factorization 2, ha, x.factorization 11, hb, c,
    cofactor_mem (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide))
      (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide))
      cb, form⟩

private def witness : ℕ → ℕ
  | 520191 => 3
  | 715263 => 3
  | 983487 => 3
  | 1040383 => 17
  | 1352041 => 1093
  | 1352295 => 3
  | 1430527 => 7
  | 1966975 => 5
  | 2080513 => 71
  | 2080767 => 3
  | 2491993 => 7
  | 2704083 => 3
  | _ => 0

private def row (a b c : ℕ) : Bool :=
  let p := 254 * (2 ^ a * 11 ^ b * c) - 1
  if 493567 ≤ p ∧ p < 2704591 ∧ p ≠ 676147 ∧ p ≠ 1397761 then
    let d := witness p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedA (a : ℕ) : Bool :=
  (List.range 4).all (fun b => cofactors.all (row a b))

private theorem checkedRows (a : Fin 14) : checkedA a = true := by
  fin_cases a <;> decide +kernel

private theorem checked_source {p a b c : ℕ} (hp : p.Prime)
    (hlo : 493567 ≤ p) (hhi : p < 2704591) (ha : a ≤ 13) (hb : b ≤ 3)
    (hc : c ∈ cofactors) (heq : p + 1 = 254 * (2 ^ a * 11 ^ b * c)) :
    p = 676147 ∨ p = 1397761 := by
  by_contra! hne
  have hrow := List.all_eq_true.mp
    (List.all_eq_true.mp (checkedRows ⟨a, by omega⟩) b (List.mem_range.mpr (by omega))) c hc
  have eq : 254 * (2 ^ a * 11 ^ b * c) - 1 = p := by rw [← heq, Nat.add_sub_cancel]
  have hyp : 493567 ≤ p ∧ p < 2704591 ∧ p ≠ 676147 ∧ p ≠ 1397761 :=
    ⟨hlo, hhi, hne.1, hne.2⟩
  have valid : 1 < witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [row, eq, if_pos hyp] using hrow)
  exact Nat.not_prime_of_dvd_of_lt valid.2.2 valid.1 valid.2.1 hp

/-- The small simple sources of 127 in the branch with minimum 493567. -/
theorem source127_cases {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hsource1933 : ∀ q ∈ P, 1933 ∣ q + 1 → 3726823 ≤ q)
    (h493567 : 493567 ∈ P)
    (hcut : ∀ q ∈ P, q ∉ core → 493567 ≤ q)
    (hp : p ∈ P) (hd : 127 ∣ p + 1) :
    p = 676147 ∨ p = 1397761 ∨ 2704591 ≤ p := by
  by_cases hb : 2704591 ≤ p
  · exact Or.inr (Or.inr hb)
  have hsmall : p < 2704591 := Nat.lt_of_not_ge hb
  have hpOut : p ∉ core := by
    intro h
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
  have hlo := hcut p hp hpOut
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 127)
    (two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
  change p + 1 = 254 * k at hk
  have hk0 : 0 < k := by omega
  have hkl : k < 10648 := by omega
  have hdk : k ∣ p + 1 := hk.symm ▸ dvd_mul_left _ _
  have hz : Nat.Prime 11 := by decide
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun _ hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP hz (by decide) E hm
  have h61d := sixty_one_dvd_eleven_pow_add_one he
  have avoids {q r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
      (hr : r ∈ core) (hdr : q ∣ r + 1) (hqd : q ∣ p + 1) : False :=
    hpOut (F3 q hq hq2 (by simpa using hq11) p hp r (hC hr) hqd hdr ▸ hr)
  have hkshape : k - 1 + 1 = k := by omega
  have hsupport : (k - 1 + 1).primeFactors ⊆ ({2, 11, 5323, 5503, 8191, 9811} : Finset ℕ) := by
    rw [hkshape]
    intro q hq
    obtain ⟨hqp, hqk, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases hq2 : q = 2
    · subst q; decide
    by_cases hq11 : q = 11
    · subst q; decide
    have hqd := hqk.trans hdk
    have hqP := F1 q hqp hq2 (by simpa using hq11) p hp hqd
    have hqle := Nat.le_of_dvd hk0 hqk
    have hqC : q ∈ core := by
      by_contra hno
      have := hcut q hqP hno
      omega
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hqC
    rcases hqC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact (hpOut (h3 p hp hqd ▸ (by decide : 5 ∈ core))).elim
    · exact (h5 p hp hqd).elim
    · exact (avoids hqp hq2 hq11 (by decide : 223 ∈ core) (by decide) hqd).elim
    · exact (avoids hqp hq2 hq11 (by decide : 61 ∈ core) (by decide) hqd).elim
    · exact (avoids hqp hq2 hq11 (by decide : 5503 ∈ core) (by decide) hqd).elim
    · exact (F8 61 hqp hq2 (by decide) h61d p hp hqd).elim
    · have hqpow : 127 * 127 ∣ p + 1 := by
        rcases hqk with ⟨a, ha⟩
        exact ⟨2 * a, by rw [hk, ha]; ring⟩
      exact (F6 127 hqp hq2 (by decide) p hp hqpow).elim
    · exact (avoids hqp hq2 hq11 (by decide : 9811 ∈ core) (by decide) hqd).elim
    · have eq := F3 241 hqp hq2 (by decide) p hp 493567 h493567 hqd (by decide)
      exact ((by decide : ¬ (127 : ℕ) ∣ 493567 + 1) (eq ▸ hd)).elim
    · exact (avoids hqp hq2 hq11 (by decide : 1933 ∈ core) (by decide) hqd).elim
    · have hlarge := hsource1933 p hp hqd
      omega
    · decide
    · decide
    · decide
    · decide
  have hsq : ∀ q ∈ ({5323, 5503, 8191, 9811} : Finset ℕ), ¬ q * q ∣ k - 1 + 1 := by
    rw [hkshape]
    intro q hq hd'
    have dle := Nat.le_of_dvd hk0 hd'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨a, ha, b, hb', c, hc, hform⟩ :=
    shape_of_supported_successor (p := k - 1) (by omega) hsupport hsq
  have hcases := checked_source (hP p hp).1 hlo hsmall ha hb' hc (by rw [hform, hkshape, hk])
  exact hcases.imp_right Or.inl

end OMA.Erdos1052Z11Source127At493567
