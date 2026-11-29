import Erdos1052Z11SourcesWith9811
import Erdos1052Z11Sources5503After223
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SecondWith524287

open scoped BigOperators
open OMA.Erdos1052Z11CutoffWith9811 (core)
open OMA.Erdos1052Z11SourcesWith9811 (assigned_source9811_ge)
open OMA.Erdos1052Z11Sources5503After223 (source5503_cases_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private factorization_le_of_lt_power sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private two_dvd_succ from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def cofactors : List ℕ := [1, 127, 241, 5323, 8191, 30607, 676021, 1040257, 1282843]

private def oddProduct (a b c d : ℕ) : ℕ :=
  127 ^ a * 241 ^ b * 5323 ^ c * 8191 ^ d

private theorem checkedCofactors : ∀ a b c d : Fin 2,
    1500000 < oddProduct a b c d ∨ oddProduct a b c d ∈ cofactors := by decide +kernel

private theorem cofactor_mem {a b c d : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hd : d ≤ 1) (hbound : oddProduct a b c d ≤ 1500000) :
    oddProduct a b c d ∈ cofactors :=
  (checkedCofactors ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩
    ⟨d, by omega⟩).resolve_left (not_lt_of_ge hbound)

private theorem shape_of_supported_successor {p : ℕ}
    (bound : p < 1500000)
    (support : (p + 1).primeFactors ⊆ ({2, 11, 127, 241, 5323, 8191} : Finset ℕ))
    (squarefree : ∀ q ∈ ({127, 241, 5323, 8191} : Finset ℕ), ¬ q * q ∣ p + 1) :
    ∃ a ≤ 20, ∃ b ≤ 5, ∃ c ∈ cofactors, 2 ^ a * 11 ^ b * c = p + 1 := by
  let x := p + 1
  have hx : x ≠ 0 := Nat.succ_ne_zero p
  have xbound : x ≤ 1500000 := Nat.succ_le_of_lt bound
  let S : Finset ℕ := {2, 11, 127, 241, 5323, 8191}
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
  have small (q : ℕ) (hq : q.Prime) (hqS : q ∈ ({127, 241, 5323, 8191} : Finset ℕ)) :
      x.factorization q ≤ 1 := by
    by_contra! h
    have hd := (hq.pow_dvd_iff_le_factorization hx).mpr h
    exact squarefree q hqS (by simpa only [pow_two] using hd)
  let c := oddProduct (x.factorization 127) (x.factorization 241)
    (x.factorization 5323) (x.factorization 8191)
  have expanded : ∏ q ∈ S, q ^ x.factorization q =
      2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c := by
    dsimp only [S, c, oddProduct]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [mul_assoc]
  have form : 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c = x :=
    expanded.symm.trans hprod
  have cb : c ≤ 1500000 := calc
    c ≤ 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c :=
      Nat.le_mul_of_pos_left c (by positivity)
    _ = x := form
    _ ≤ 1500000 := xbound
  have ha : x.factorization 2 ≤ 20 :=
    factorization_le_of_lt_power (Nat.pos_of_ne_zero hx) Nat.prime_two
      (lt_of_le_of_lt xbound (by decide))
  have hb : x.factorization 11 ≤ 5 :=
    factorization_le_of_lt_power (Nat.pos_of_ne_zero hx) (by decide)
      (lt_of_le_of_lt xbound (by decide))
  exact ⟨x.factorization 2, ha, x.factorization 11, hb, c,
    cofactor_mem (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide))
      (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide))
      cb, form⟩

/-- Candidates for the second prime outside the 9811 core when the first is 524287. -/
def candidates : Finset ℕ :=
  {676147, 933151, 979423, 1048447, 1048573, 1283083, 1397761}

private def witness : ℕ → ℕ
  | 641541 => 3
  | 644203 => 7
  | 673353 => 3
  | 678655 => 5
  | 681343 => 13
  | 681471 => 3
  | 715263 => 3
  | 720807 => 3
  | 720895 => 5
  | 936847 => 271
  | 937023 => 3
  | 983487 => 3
  | 987135 => 3
  | 991231 => 23
  | 1040383 => 17
  | 1048575 => 3
  | 1288165 => 5
  | 1288407 => 3
  | 1346707 => 347
  | 1352041 => 1093
  | 1352295 => 3
  | 1357311 => 3
  | 1362687 => 3
  | 1362943 => 83
  | 1430527 => 7
  | 1441615 => 5
  | 1441791 => 3
  | _ => 0

private def row (p : ℕ) : Bool :=
  if 524287 < p ∧ p < 1500000 ∧ p % 2 = 1 ∧ p ∉ candidates then
    let d := witness p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedA (a : ℕ) : Bool :=
  (List.range 6).all (fun b => cofactors.all (fun c => row (2 ^ a * 11 ^ b * c - 1)))

private theorem checkedRows (a : Fin 21) : checkedA a = true := by
  fin_cases a <;> decide +kernel

private theorem candidate_of_shape {p a b c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hlo : 524287 < p) (hbound : p < 1500000)
    (ha : a ≤ 20) (hb : b ≤ 5) (hc : c ∈ cofactors)
    (hshape : 2 ^ a * 11 ^ b * c = p + 1) :
    p ∈ candidates := by
  by_contra! hne
  have ha' : checkedA a = true := checkedRows ⟨a, by omega⟩
  unfold checkedA at ha'
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp ha' b (List.mem_range.mpr (by omega))) c hc
  have hpeq : 2 ^ a * 11 ^ b * c - 1 = p := by rw [hshape, Nat.add_sub_cancel]
  rw [hpeq] at hrow
  have hcond : 524287 < p ∧ p < 1500000 ∧ p % 2 = 1 ∧ p ∉ candidates :=
    ⟨hlo, hbound, Nat.odd_iff.mp (hp.odd_of_ne_two hp2), hne⟩
  have hw : 1 < witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [row, if_pos hcond] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hw.2.2 hw.1 hw.2.1 hp

private theorem second_successor_support {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hsource1933 : ∀ q ∈ P, 1933 ∣ q + 1 → 3726823 ≤ q)
    (hp : p ∈ P) (hout : p ∉ core)
    (hmin : ∀ q ∈ P, q ∉ core → q ≠ 524287 → p ≤ q)
    (hbound : p < 1500000) (hne1048573 : p ≠ 1048573) (hne1397761 : p ≠ 1397761) :
    (p + 1).primeFactors ⊆ ({2, 11, 127, 241, 5323, 8191} : Finset ℕ) ∧
      (∀ q ∈ ({127, 241, 5323, 8191} : Finset ℕ), ¬ q * q ∣ p + 1) := by
  have hz : Nat.Prime 11 := by decide
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun _ hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP hz (by decide) E hm
  have h61d := sixty_one_dvd_eleven_pow_add_one he
  have avoids {q r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
      (hr : r ∈ core) (hdr : q ∣ r + 1) : ¬ q ∣ p + 1 :=
    fun hqd => hout (F3 q hq hq2 (by simpa using hq11) p hp r (hC hr) hqd hdr ▸ hr)
  have allowed (q : ℕ) (hqp : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
      (hqd : q ∣ p + 1) :
      q = 127 ∨ q = 241 ∨ q = 5323 ∨ q = 9811 ∨ q = 8191 := by
    by_cases hq524 : q = 524287
    · subst q
      obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 524287)
        (two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hqd
      change p + 1 = 1048574 * k at hk
      exact (hne1048573 (by omega)).elim
    have hqP := F1 q hqp hq2 (by simpa using hq11) p hp hqd
    have hqle := two_mul_le hqp hq2 (hP p hp).1 (hP p hp).2 hqd
    have hqsmall := hqp.two_le
    have hqC : q ∈ core := by
      by_contra hno
      have := hmin q hqP hno hq524
      omega
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hqC
    rcases hqC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact (hout (h3 p hp hqd ▸ (by decide : 5 ∈ core))).elim
    · exact (h5 p hp hqd).elim
    · exact (avoids hqp hq2 hq11 (by decide : 223 ∈ core) (by decide) hqd).elim
    · exact (avoids hqp hq2 hq11 (by decide : 61 ∈ core) (by decide) hqd).elim
    · exact (avoids hqp hq2 hq11 (by decide : 5503 ∈ core) (by decide) hqd).elim
    · exact (F8 61 hqp hq2 (by decide) h61d p hp hqd).elim
    · decide
    · exact (avoids hqp hq2 hq11 (by decide : 9811 ∈ core) (by decide) hqd).elim
    · decide
    · exact (avoids hqp hq2 hq11 (by decide : 1933 ∈ core) (by decide) hqd).elim
    · have hlarge := hsource1933 p hp hqd
      omega
    · decide
    · rcases source5503_cases_of_balance hP hm he (hC (by decide : 223 ∈ core))
          (hC (by decide : 5503 ∈ core)) E hp hqd with rfl | h | h
      · exact (hne1397761 rfl).elim
      · omega
      · omega
    · decide
    · decide
  have no9811 : ¬ 9811 ∣ p + 1 := by
    intro hd
    obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 9811)
      (two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
    have hkpos : 0 < k := by omega
    have hklt : k < 77 := by omega
    have smallest (q : ℕ) (hqp : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
        (hqd : q ∣ p + 1) : 9811 ≤ q := by
      by_cases hq : q = 9811
      · exact hq.ge
      have hqm := hqd
      rw [hk] at hqm
      have hqk : q ∣ k := (hqp.dvd_mul.mp hqm).resolve_left (fun hqmul =>
        (hqp.dvd_mul.mp hqmul).elim
          (fun hqdiv => hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hqdiv))
          (fun hqdiv => hq ((Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp hqdiv)))
      have hqle := Nat.le_of_dvd hkpos hqk
      rcases allowed q hqp hq2 hq11 hqd with h | h | h | h | h <;> omega
    have hbig := assigned_source9811_ge hP E hC hp hd smallest
    omega
  constructor
  · intro q hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases hq2 : q = 2
    · subst q; decide
    by_cases hq11 : q = 11
    · subst q; decide
    rcases allowed q hqp hq2 hq11 hqd with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact (no9811 hqd).elim
    · decide
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact F6 _ (by norm_num) (by decide) (by decide) p hp

/-- Classify the second additional prime once it is known to be below 1500000. -/
theorem second_additional_cases {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hsource1933 : ∀ q ∈ P, 1933 ∣ q + 1 → 3726823 ≤ q)
    (hp : p ∈ P) (hout : p ∉ core) (hlo : 524287 < p)
    (hmin : ∀ q ∈ P, q ∉ core → q ≠ 524287 → p ≤ q) (hbound : p < 1500000) :
    p ∈ candidates := by
  by_cases h1048573 : p = 1048573
  · subst p; decide
  by_cases h1397761 : p = 1397761
  · subst p; decide
  obtain ⟨hsupport, hsq⟩ :=
    second_successor_support hP E hm he hC hsource1933 hp hout hmin hbound h1048573 h1397761
  obtain ⟨a, ha, b, hb, c, hc, hshape⟩ := shape_of_supported_successor hbound hsupport hsq
  exact candidate_of_shape (hP p hp).1 (hP p hp).2 hlo hbound ha hb hc hshape

end OMA.Erdos1052Z11SecondWith524287
