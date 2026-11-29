import Erdos1052Z11Branch223Support
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11LeastExtraLarge1933Source

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private factorization_le_of_lt_power sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- The required simple primes when the small sources of 1933 are excluded. -/
def core : Finset ℕ := {3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1933, 5323, 5503, 8191, 16381}
private def cofactors : List ℕ := [1, 127, 223, 241, 5323, 5503, 16381, 28321, 30607, 53743]

private def oddProduct (a b c d f g : ℕ) : ℕ :=
  127 ^ a * 223 ^ b * 241 ^ c * 5323 ^ d * 5503 ^ f * 16381 ^ g

private theorem checkedCofactors : ∀ a b c d f g : Fin 2,
    234253 < oddProduct a b c d f g ∨ oddProduct a b c d f g ∈ cofactors := by decide +kernel

private theorem cofactor_mem {a b c d f g : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hd : d ≤ 1) (hf : f ≤ 1) (hg : g ≤ 1)
    (hbound : oddProduct a b c d f g ≤ 234253) :
    oddProduct a b c d f g ∈ cofactors :=
  (checkedCofactors ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩
    ⟨d, by omega⟩ ⟨f, by omega⟩ ⟨g, by omega⟩).resolve_left (not_lt_of_ge hbound)

private theorem shape_of_supported_successor {p : ℕ}
    (bound : p < 234253)
    (support : (p + 1).primeFactors ⊆ ({2, 11, 127, 223, 241, 5323, 5503, 16381} : Finset ℕ))
    (squarefree : ∀ q ∈ ({127, 223, 241, 5323, 5503, 16381} : Finset ℕ), ¬ q * q ∣ p + 1) :
    ∃ a ≤ 17, ∃ b ≤ 5, ∃ c ∈ cofactors, 2 ^ a * 11 ^ b * c = p + 1 := by
  let x := p + 1
  have hx : x ≠ 0 := Nat.succ_ne_zero p
  have xbound : x ≤ 234253 := Nat.succ_le_of_lt bound
  let S : Finset ℕ := {2, 11, 127, 223, 241, 5323, 5503, 16381}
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
  have small (q : ℕ) (hq : q.Prime) (hqS : q ∈ ({127, 223, 241, 5323, 5503, 16381} : Finset ℕ)) :
      x.factorization q ≤ 1 := by
    by_contra! h
    have hd := (hq.pow_dvd_iff_le_factorization hx).mpr h
    exact squarefree q hqS (by simpa only [pow_two] using hd)
  let c := oddProduct (x.factorization 127) (x.factorization 223) (x.factorization 241)
    (x.factorization 5323) (x.factorization 5503) (x.factorization 16381)
  have expanded : ∏ q ∈ S, q ^ x.factorization q =
      2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c := by
    dsimp only [S, c, oddProduct]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [mul_assoc]
  have form : 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c = x :=
    expanded.symm.trans hprod
  have cb : c ≤ 234253 := calc
    c ≤ 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c :=
      Nat.le_mul_of_pos_left c (by positivity)
    _ = x := form
    _ ≤ 234253 := xbound
  have ha : x.factorization 2 ≤ 17 :=
    factorization_le_of_lt_power (Nat.pos_of_ne_zero hx) Nat.prime_two
      (lt_of_le_of_lt xbound (by decide))
  have hb : x.factorization 11 ≤ 5 :=
    factorization_le_of_lt_power (Nat.pos_of_ne_zero hx) (by decide)
      (lt_of_le_of_lt xbound (by decide))
  exact ⟨x.factorization 2, ha, x.factorization 11, hb, c,
    cofactor_mem (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide))
      (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide))
      (small _ (by norm_num) (by decide)) (small _ (by norm_num) (by decide)) cb, form⟩

private def witness : ℕ → ℕ
  | 15 => 3
  | 21 => 3
  | 63 => 3
  | 87 => 3
  | 175 => 5
  | 253 => 11
  | 255 => 3
  | 351 => 3
  | 445 => 5
  | 481 => 13
  | 483 => 3
  | 507 => 3
  | 511 => 7
  | 703 => 19
  | 891 => 3
  | 963 => 3
  | 1015 => 5
  | 1023 => 3
  | 1407 => 3
  | 1927 => 41
  | 1935 => 3
  | 2031 => 3
  | 2047 => 23
  | 2661 => 3
  | 2793 => 3
  | 2815 => 5
  | 3567 => 3
  | 3855 => 3
  | 3871 => 7
  | 4063 => 17
  | 4095 => 3
  | 4905 => 3
  | 5301 => 3
  | 5587 => 37
  | 5631 => 3
  | 7135 => 5
  | 7711 => 11
  | 7743 => 3
  | 8127 => 3
  | 10603 => 23
  | 10645 => 5
  | 10647 => 3
  | 11005 => 5
  | 11175 => 3
  | 11263 => 7
  | 14271 => 3
  | 15423 => 3
  | 15487 => 17
  | 16255 => 5
  | 16383 => 3
  | 19623 => 3
  | 21207 => 3
  | 21291 => 3
  | 21295 => 5
  | 22011 => 3
  | 22351 => 7
  | 22527 => 3
  | 28543 => 17
  | 29281 => 7
  | 30733 => 73
  | 30847 => 109
  | 30975 => 3
  | 32511 => 3
  | 32761 => 181
  | 32767 => 7
  | 39247 => 13
  | 42415 => 5
  | 42583 => 97
  | 42591 => 3
  | 44023 => 7
  | 44703 => 3
  | 45055 => 5
  | 53965 => 5
  | 56641 => 13
  | 57087 => 3
  | 58563 => 3
  | 61213 => 41
  | 61467 => 3
  | 61695 => 3
  | 61951 => 41
  | 65023 => 7
  | 65523 => 3
  | 65535 => 3
  | 78495 => 3
  | 84831 => 3
  | 85167 => 3
  | 85183 => 7
  | 88047 => 3
  | 89407 => 29
  | 90111 => 3
  | 107485 => 5
  | 107931 => 3
  | 113283 => 3
  | 114175 => 5
  | 116643 => 3
  | 117105 => 3
  | 121065 => 3
  | 122427 => 3
  | 122935 => 5
  | 123391 => 163
  | 123903 => 3
  | 130047 => 3
  | 131047 => 7
  | 156991 => 37
  | 169663 => 13
  | 170335 => 5
  | 170367 => 3
  | 176095 => 5
  | 178815 => 3
  | 180223 => 229
  | 214971 => 3
  | 226567 => 11
  | 228351 => 3
  | 233287 => 79
  | _ => 0

private def row (p : ℕ) : Bool :=
  if 2 ≤ p ∧ p < 234253 ∧ p % 2 = 1 ∧ p ∉ core ∧ p ≠ 1783 ∧ p ≠ 9811 ∧
      p ≠ 58321 ∧ p ≠ 117127 ∧ p ≠ 131071 ∧ p ≠ 215863 ∧ p ≠ 234211 then
    let d := witness p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedA (a : ℕ) : Bool :=
  (List.range 6).all (fun b => cofactors.all (fun c => row (2 ^ a * 11 ^ b * c - 1)))

private theorem checkedRows (a : Fin 18) : checkedA a = true := by
  fin_cases a <;> decide +kernel

private theorem candidate_of_shape {p a b c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hbound : p < 234253) (hcore : p ∉ core) (h1783 : p ≠ 1783) (h9811 : p ≠ 9811)
    (ha : a ≤ 17) (hb : b ≤ 5) (hc : c ∈ cofactors)
    (hshape : 2 ^ a * 11 ^ b * c = p + 1) :
    p = 58321 ∨ p = 117127 ∨ p = 131071 ∨ p = 215863 ∨ p = 234211 := by
  by_contra! hne
  have ha' : checkedA a = true := checkedRows ⟨a, by omega⟩
  unfold checkedA at ha'
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp ha' b (List.mem_range.mpr (by omega))) c hc
  have hpeq : 2 ^ a * 11 ^ b * c - 1 = p := by rw [hshape, Nat.add_sub_cancel]
  rw [hpeq] at hrow
  have hcond : 2 ≤ p ∧ p < 234253 ∧ p % 2 = 1 ∧ p ∉ core ∧ p ≠ 1783 ∧ p ≠ 9811 ∧
      p ≠ 58321 ∧ p ≠ 117127 ∧ p ≠ 131071 ∧ p ≠ 215863 ∧ p ≠ 234211 :=
    ⟨hp.two_le, hbound, Nat.odd_iff.mp (hp.odd_of_ne_two hp2), hcore, h1783, h9811, hne⟩
  have hw : 1 < witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [row, if_pos hcond] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hw.2.2 hw.1 hw.2.1 hp

/-- The possible least simple prime outside the fifteen required primes below 234253. -/
theorem least_additional_cases {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hno1783 : 1783 ∉ P) (hno9811 : 9811 ∉ P)
    (hsource1933 : ∀ q ∈ P, 1933 ∣ q + 1 → 3726823 ≤ q)
    (hp : p ∈ P) (hout : p ∉ core)
    (hmin : ∀ q ∈ P, q ∉ core → p ≤ q) (hbound : p < 234253) :
    p = 58321 ∨ p = 117127 ∨ p = 131071 ∨ p = 215863 ∨ p = 234211 := by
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
  have hsupport : (p + 1).primeFactors ⊆
      ({2, 11, 127, 223, 241, 5323, 5503, 16381} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases hq2 : q = 2
    · subst q; decide
    by_cases hq11 : q = 11
    · subst q; decide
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
    · decide
    · decide
    · exact (avoids hqp hq2 hq11 (by decide : 1933 ∈ core) (by decide) hqd).elim
    · have hlarge := hsource1933 p hp hqd
      omega
    · decide
    · decide
    · exact (avoids hqp hq2 hq11 (by decide : 16381 ∈ core) (by decide) hqd).elim
    · decide
  have hsquarefree : ∀ q ∈ ({127, 223, 241, 5323, 5503, 16381} : Finset ℕ),
      ¬ q * q ∣ p + 1 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact F6 _ (by norm_num) (by decide) (by decide) p hp
  obtain ⟨a, ha, b, hb, c, hc, hshape⟩ :=
    shape_of_supported_successor hbound hsupport hsquarefree
  exact candidate_of_shape (hP p hp).1 (hP p hp).2 hbound hout
    (fun heq => hno1783 (heq ▸ hp)) (fun heq => hno9811 (heq ▸ hp)) ha hb hc hshape

/-- Select and classify the least additional prime once a prime below the cutoff is known. -/
theorem exists_least_additional_cases {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hno1783 : 1783 ∉ P) (hno9811 : 9811 ∉ P)
    (hsource1933 : ∀ q ∈ P, 1933 ∣ q + 1 → 3726823 ≤ q)
    (hex : ∃ q ∈ P, q ∉ core ∧ q < 234253) :
    ∃ p ∈ P, p ∉ core ∧ (p = 58321 ∨ p = 117127 ∨ p = 131071 ∨ p = 215863 ∨ p = 234211) ∧
      ∀ q ∈ P, q ∉ core → p ≤ q := by
  obtain ⟨q, hq, hqout, hqbound⟩ := hex
  let R := P.filter (fun p => p ∉ core)
  have hR : R.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hqout⟩⟩
  let p := R.min' hR
  obtain ⟨hp, hpout⟩ := Finset.mem_filter.mp (Finset.min'_mem R hR)
  have hmin (r : ℕ) (hr : r ∈ P) (hrout : r ∉ core) : p ≤ r :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hr, hrout⟩)
  exact ⟨p, hp, hpout, least_additional_cases hP E hm he hC hno1783 hno9811
    hsource1933 hp hpout hmin (lt_of_le_of_lt (hmin q hq hqout) hqbound), hmin⟩

end OMA.Erdos1052Z11LeastExtraLarge1933Source
