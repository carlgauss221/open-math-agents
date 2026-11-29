import Erdos1052Z11SourcesWith9811
import Erdos1052Z11Sources5503After223
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11LeastExtraWith9811

open scoped BigOperators
open OMA.Erdos1052Z11CutoffWith9811 (core additional_ge_92300_of_balance)
open OMA.Erdos1052Z11SourcesWith9811 (assigned_source9811_ge)
open OMA.Erdos1052Z11Sources5503After223 (source5503_cases_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private factorization_le_of_lt_power sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private two_dvd_succ from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def cofactors : List ℕ := [1, 127, 241, 5323, 8191, 30607, 676021]

private def oddProduct (a b c d : ℕ) : ℕ :=
  127 ^ a * 241 ^ b * 5323 ^ c * 8191 ^ d

private theorem checkedCofactors : ∀ a b c d : Fin 2,
    1000000 < oddProduct a b c d ∨ oddProduct a b c d ∈ cofactors := by decide +kernel

private theorem cofactor_mem {a b c d : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hd : d ≤ 1) (hbound : oddProduct a b c d ≤ 1000000) :
    oddProduct a b c d ∈ cofactors :=
  (checkedCofactors ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩
    ⟨d, by omega⟩).resolve_left (not_lt_of_ge hbound)

private theorem shape_of_supported_successor {p : ℕ}
    (bound : p < 1000000)
    (support : (p + 1).primeFactors ⊆ ({2, 11, 127, 241, 5323, 8191} : Finset ℕ))
    (squarefree : ∀ q ∈ ({127, 241, 5323, 8191} : Finset ℕ), ¬ q * q ∣ p + 1) :
    ∃ a ≤ 19, ∃ b ≤ 5, ∃ c ∈ cofactors, 2 ^ a * 11 ^ b * c = p + 1 := by
  let x := p + 1
  have hx : x ≠ 0 := Nat.succ_ne_zero p
  have xbound : x ≤ 1000000 := Nat.succ_le_of_lt bound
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
  have cb : c ≤ 1000000 := calc
    c ≤ 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c :=
      Nat.le_mul_of_pos_left c (by positivity)
    _ = x := form
    _ ≤ 1000000 := xbound
  have ha : x.factorization 2 ≤ 19 :=
    factorization_le_of_lt_power (Nat.pos_of_ne_zero hx) Nat.prime_two
      (lt_of_le_of_lt xbound (by decide))
  have hb : x.factorization 11 ≤ 5 :=
    factorization_le_of_lt_power (Nat.pos_of_ne_zero hx) (by decide)
      (lt_of_le_of_lt xbound (by decide))
  exact ⟨x.factorization 2, ha, x.factorization 11, hb, c,
    cofactor_mem (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide))
      (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide))
      cb, form⟩

private def witness : ℕ → ℕ
  | 116643 => 3
  | 117105 => 3
  | 122427 => 3
  | 122935 => 5
  | 123391 => 163
  | 123903 => 3
  | 130047 => 3
  | 131055 => 3
  | 169663 => 13
  | 170335 => 5
  | 170367 => 3
  | 178815 => 3
  | 180201 => 3
  | 180223 => 229
  | 233287 => 79
  | 234255 => 3
  | 244855 => 5
  | 245871 => 3
  | 246783 => 3
  | 247807 => 7
  | 260095 => 5
  | 262143 => 3
  | 322101 => 3
  | 338073 => 3
  | 339327 => 3
  | 340671 => 3
  | 340735 => 5
  | 357631 => 43
  | 360403 => 383
  | 360447 => 3
  | 466575 => 3
  | 468423 => 3
  | 468511 => 257
  | 489711 => 3
  | 491743 => 7
  | 495615 => 3
  | 520191 => 3
  | 524223 => 3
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
  | _ => 0

private def row (p : ℕ) : Bool :=
  if 92300 ≤ p ∧ p < 1000000 ∧ p % 2 = 1 ∧
      p ≠ 117127 ∧ p ≠ 131071 ∧ p ≠ 234211 ∧ p ≠ 262111 ∧ p ≠ 493567 ∧ p ≠ 524287 ∧
      p ≠ 676147 ∧ p ≠ 933151 ∧ p ≠ 979423 then
    let d := witness p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedA (a : ℕ) : Bool :=
  (List.range 6).all (fun b => cofactors.all (fun c => row (2 ^ a * 11 ^ b * c - 1)))

private theorem checkedRows (a : Fin 20) : checkedA a = true := by
  fin_cases a <;> decide +kernel

private theorem candidate_of_shape {p a b c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hlo : 92300 ≤ p) (hbound : p < 1000000)
    (ha : a ≤ 19) (hb : b ≤ 5) (hc : c ∈ cofactors)
    (hshape : 2 ^ a * 11 ^ b * c = p + 1) :
    p = 117127 ∨ p = 131071 ∨ p = 234211 ∨ p = 262111 ∨ p = 493567 ∨ p = 524287 ∨
      p = 676147 ∨ p = 933151 ∨ p = 979423 := by
  by_contra! hne
  have ha' : checkedA a = true := checkedRows ⟨a, by omega⟩
  unfold checkedA at ha'
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp ha' b (List.mem_range.mpr (by omega))) c hc
  have hpeq : 2 ^ a * 11 ^ b * c - 1 = p := by rw [hshape, Nat.add_sub_cancel]
  rw [hpeq] at hrow
  have hcond : 92300 ≤ p ∧ p < 1000000 ∧ p % 2 = 1 ∧
      p ≠ 117127 ∧ p ≠ 131071 ∧ p ≠ 234211 ∧ p ≠ 262111 ∧ p ≠ 493567 ∧ p ≠ 524287 ∧
      p ≠ 676147 ∧ p ≠ 933151 ∧ p ≠ 979423 :=
    ⟨hlo, hbound, Nat.odd_iff.mp (hp.odd_of_ne_two hp2), hne⟩
  have hw : 1 < witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [row, if_pos hcond] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hw.2.2 hw.1 hw.2.1 hp

/-- The successor of the least additional simple prime below a million
has no prime factors outside the six displayed primes. Its factors other
than 2 and 11 occur to exponent at most one. -/
theorem least_successor_support {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hsource1933 : ∀ q ∈ P, 1933 ∣ q + 1 → 3726823 ≤ q)
    (hp : p ∈ P) (hout : p ∉ core)
    (hmin : ∀ q ∈ P, q ∉ core → p ≤ q) (hbound : p < 1000000) :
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
    have hqP := F1 q hqp hq2 (by simpa using hq11) p hp hqd
    have hqle := two_mul_le hqp hq2 (hP p hp).1 (hP p hp).2 hqd
    have hqsmall := hqp.two_le
    have hqC : q ∈ core := by
      by_contra hno
      have := hmin q hqP hno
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
          (hC (by decide : 5503 ∈ core)) E hp hqd with h | h | h <;> omega
    · decide
    · decide
  have no9811 : ¬ 9811 ∣ p + 1 := by
    intro hd
    obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 9811)
      (two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
    have hkpos : 0 < k := by omega
    have hklt : k < 51 := by omega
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

/-- Classify the possible least simple primes outside the 9811 core
below a million. -/
theorem least_additional_cases {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hsource1933 : ∀ q ∈ P, 1933 ∣ q + 1 → 3726823 ≤ q)
    (hp : p ∈ P) (hout : p ∉ core)
    (hmin : ∀ q ∈ P, q ∉ core → p ≤ q) (hbound : p < 1000000) :
    p = 117127 ∨ p = 131071 ∨ p = 234211 ∨ p = 262111 ∨ p = 493567 ∨ p = 524287 ∨
      p = 676147 ∨ p = 933151 ∨ p = 979423 := by
  obtain ⟨hsupport, hsq⟩ := least_successor_support hP E hm he hC hsource1933 hp hout hmin hbound
  obtain ⟨a, ha, b, hb, c, hc, hshape⟩ := shape_of_supported_successor hbound hsupport hsq
  exact candidate_of_shape (hP p hp).1 (hP p hp).2
    (additional_ge_92300_of_balance hP E hC hp hout) hbound ha hb hc hshape

/-- Select and classify the least additional prime if some additional prime
is below a million. -/
theorem exists_least_additional_cases {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hsource1933 : ∀ q ∈ P, 1933 ∣ q + 1 → 3726823 ≤ q)
    (hex : ∃ q ∈ P, q ∉ core ∧ q < 1000000) :
    ∃ p ∈ P, p ∉ core ∧ (p = 117127 ∨ p = 131071 ∨ p = 234211 ∨ p = 262111 ∨
      p = 493567 ∨ p = 524287 ∨ p = 676147 ∨ p = 933151 ∨ p = 979423) ∧
      ∀ q ∈ P, q ∉ core → p ≤ q := by
  obtain ⟨q, hq, hqout, hqbound⟩ := hex
  let R := P.filter (fun p => p ∉ core)
  have hR : R.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hqout⟩⟩
  let p := R.min' hR
  obtain ⟨hp, hpout⟩ := Finset.mem_filter.mp (Finset.min'_mem R hR)
  have hmin (r : ℕ) (hr : r ∈ P) (hrout : r ∉ core) : p ≤ r :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hr, hrout⟩)
  exact ⟨p, hp, hpout, least_additional_cases hP E hm he hC hsource1933 hp hpout hmin
    (lt_of_le_of_lt (hmin q hq hqout) hqbound), hmin⟩

end OMA.Erdos1052Z11LeastExtraWith9811
