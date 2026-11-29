import Erdos1052Z11Without240283
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SecondWith30271

open scoped BigOperators
open OMA.Erdos1052Z11Without240283
  (core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_mul_le prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private factorization_le_of_lt_power sixty_one_dvd_eleven_pow_add_one
  from Erdos1052Z11Branch223Support

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The twelve-prime core in the branch without 240283, enlarged by 30271. -/
def extendedCore : Finset ℕ := insert 30271 core

private def cofactors : List ℕ := [1, 30271, 127, 241, 1783, 1933, 30607, 226441, 245491, 429703, 465853]

private def cofactor (i j k l t : ℕ) : ℕ := 30271 ^ i * 127 ^ j * 241 ^ k * 1783 ^ l * 1933 ^ t

private theorem checked_cofactors :
    (List.range 2).all (fun i => (List.range 2).all (fun j =>
      (List.range 2).all (fun k => (List.range 2).all (fun l =>
        (List.range 2).all (fun t =>
          decide (1500000 < cofactor i j k l t ∨ cofactor i j k l t ∈ cofactors)))))) = true := by
  decide +kernel

private theorem cofactor_mem {i j k l t : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1)
    (hl : l ≤ 1) (ht : t ≤ 1) (hb : cofactor i j k l t ≤ 1500000) :
    cofactor i j k l t ∈ cofactors := by
  have h₁ := List.all_eq_true.mp checked_cofactors i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h₂ := List.all_eq_true.mp h₁ j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  have h₃ := List.all_eq_true.mp h₂ k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have h₄ := List.all_eq_true.mp h₃ l (List.mem_range.mpr (Nat.lt_succ_of_le hl))
  have h₅ := List.all_eq_true.mp h₄ t (List.mem_range.mpr (Nat.lt_succ_of_le ht))
  exact (of_decide_eq_true h₅).resolve_left (not_lt_of_ge hb)

private theorem shape_of_supported_successor {p : ℕ}
    (hprime30271 : (30271 : ℕ).Prime) (hlarge : p < 1500000)
    (support : (p + 1).primeFactors ⊆ ({2, 11, 30271, 127, 241, 1783, 1933} : Finset ℕ))
    (squarefree : ∀ q ∈ ({30271, 127, 241, 1783, 1933} : Finset ℕ), ¬ q * q ∣ p + 1) :
    ∃ a ≤ 20, ∃ b ≤ 5, ∃ c ∈ cofactors, 2 ^ a * 11 ^ b * c = p + 1 := by
  let x := p + 1
  have hpos : 0 < x := by dsimp [x]; omega
  have hbound : x ≤ 1500000 := by dsimp [x]; omega
  let S : Finset ℕ := {2, 11, 30271, 127, 241, 1783, 1933}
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
      _ = x := prod_primeFactors_pow_self hpos.ne'
  have small (q : ℕ) (hq : q.Prime) (hqS : q ∈ ({30271, 127, 241, 1783, 1933} : Finset ℕ)) :
      x.factorization q ≤ 1 := by
    by_contra! h
    have hd := (hq.pow_dvd_iff_le_factorization hpos.ne').mpr h
    exact squarefree q hqS (by simpa only [pow_two] using hd)
  let c := cofactor (x.factorization 30271) (x.factorization 127) (x.factorization 241)
    (x.factorization 1783) (x.factorization 1933)
  have hexpand : ∏ q ∈ S, q ^ x.factorization q =
      2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c := by
    dsimp only [S, c, cofactor]
    rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({11, 30271, 127, 241, 1783, 1933} : Finset ℕ)),
      Finset.prod_insert (by decide : (11 : ℕ) ∉ ({30271, 127, 241, 1783, 1933} : Finset ℕ)),
      Finset.prod_insert (by decide : (30271 : ℕ) ∉ ({127, 241, 1783, 1933} : Finset ℕ)),
      Finset.prod_insert (by decide : (127 : ℕ) ∉ ({241, 1783, 1933} : Finset ℕ)),
      Finset.prod_insert (by decide : (241 : ℕ) ∉ ({1783, 1933} : Finset ℕ)),
      Finset.prod_insert (by decide : (1783 : ℕ) ∉ ({1933} : Finset ℕ)),
      Finset.prod_singleton]
    simp only [mul_assoc]
  have hform : 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c = x :=
    hexpand.symm.trans hprod
  have hcb : c ≤ 1500000 := calc
    c ≤ 2 ^ x.factorization 2 * 11 ^ x.factorization 11 * c :=
      Nat.le_mul_of_pos_left c (by positivity)
    _ = x := hform
    _ ≤ 1500000 := hbound
  have ha : x.factorization 2 ≤ 20 :=
    factorization_le_of_lt_power hpos Nat.prime_two (hbound.trans_lt (by decide))
  have hb : x.factorization 11 ≤ 5 :=
    factorization_le_of_lt_power hpos (by decide) (hbound.trans_lt (by decide))
  refine ⟨x.factorization 2, ha, x.factorization 11, hb, c, ?_, hform⟩
  exact cofactor_mem (small 30271 hprime30271 (by decide)) (small 127 (by norm_num) (by decide))
    (small 241 (by norm_num) (by decide)) (small 1783 (by norm_num) (by decide))
    (small 1933 (by norm_num) (by decide)) hcb

/-- The possible second additional primes below 1500000. -/
def candidates : Finset ℕ :=
  {117127, 131071, 228223, 493567, 524287, 676147, 933151, 979423, 1283083, 1331923}

private def compositeWitness : ℕ → ℕ
  | 114111 => 3
  | 116643 => 3
  | 121083 => 3
  | 122427 => 3
  | 122935 => 5
  | 123391 => 163
  | 123711 => 3
  | 123903 => 3
  | 130047 => 3
  | 156903 => 3
  | 161050 => 2
  | 169036 => 2
  | 169663 => 13
  | 170103 => 3
  | 170367 => 3
  | 178815 => 3
  | 180223 => 229
  | 215742 => 2
  | 226440 => 2
  | 233287 => 79
  | 233892 => 2
  | 234255 => 3
  | 242167 => 23
  | 244855 => 5
  | 245490 => 2
  | 245871 => 3
  | 246783 => 3
  | 247423 => 11
  | 247807 => 7
  | 260095 => 5
  | 262143 => 3
  | 313807 => 13
  | 320770 => 2
  | 322101 => 3
  | 332980 => 2
  | 336676 => 2
  | 338073 => 3
  | 339327 => 3
  | 340207 => 7
  | 340735 => 5
  | 357631 => 43
  | 360447 => 3
  | 429702 => 2
  | 431485 => 5
  | 452881 => 11
  | 456447 => 3
  | 465852 => 2
  | 466575 => 3
  | 467785 => 5
  | 468511 => 257
  | 484335 => 3
  | 489711 => 3
  | 490981 => 23
  | 491743 => 7
  | 494847 => 3
  | 495615 => 3
  | 520191 => 3
  | 627615 => 3
  | 641541 => 3
  | 644203 => 7
  | 665961 => 3
  | 673353 => 3
  | 678655 => 5
  | 680415 => 3
  | 681471 => 3
  | 715263 => 3
  | 720895 => 5
  | 859405 => 5
  | 862971 => 3
  | 905763 => 3
  | 912895 => 5
  | 931705 => 5
  | 935571 => 3
  | 937023 => 3
  | 968671 => 11
  | 981963 => 3
  | 983487 => 3
  | 987135 => 3
  | 989695 => 5
  | 991231 => 23
  | 1040383 => 17
  | 1048575 => 3
  | 1255231 => 79
  | 1288407 => 3
  | 1346707 => 347
  | 1352295 => 3
  | 1357311 => 3
  | 1360831 => 41
  | 1362943 => 83
  | 1430527 => 7
  | 1441791 => 3
  | _ => 0

private def checked (p : ℕ) : Bool :=
  if 93875 ≤ p ∧ p < 1500000 ∧ p ≠ 240283 ∧ p ∉ candidates then
    let d := compositeWitness p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkPower (a : ℕ) : Bool :=
  (List.range 6).all (fun b => cofactors.all (fun c => checked (2 ^ a * 11 ^ b * c - 1)))

private theorem checkedPower (a : Fin 21) : checkPower a = true := by
  fin_cases a <;> decide +kernel

private theorem candidate_of_shape {p a b c : ℕ} (hp : p.Prime)
    (hlo : 93875 ≤ p) (hhi : p < 1500000) (hne : p ≠ 240283)
    (ha : a ≤ 20) (hb : b ≤ 5) (hc : c ∈ cofactors)
    (hshape : 2 ^ a * 11 ^ b * c = p + 1) : p ∈ candidates := by
  by_contra hOut
  have hcheck : checkPower a = true := checkedPower ⟨a, by omega⟩
  unfold checkPower at hcheck
  have hrow := List.all_eq_true.mp
    (List.all_eq_true.mp hcheck b (List.mem_range.mpr (by omega))) c hc
  have heq : 2 ^ a * 11 ^ b * c - 1 = p := by rw [hshape, Nat.add_sub_cancel]
  rw [heq] at hrow
  have hcond : 93875 ≤ p ∧ p < 1500000 ∧ p ≠ 240283 ∧ p ∉ candidates :=
    ⟨hlo, hhi, hne, hOut⟩
  have hf : 1 < compositeWitness p ∧ compositeWitness p < p ∧ compositeWitness p ∣ p :=
    of_decide_eq_true (by simpa only [checked, if_pos hcond] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hf.2.2 hf.1 hf.2.1 hp

/-- With 30271 present, it is the only simple source of 43. If all
smaller simple prime factors of the successor lie in the enlarged core,
the successor has the indicated support and is squarefree away from 2 and 11. -/
theorem successor_support_of_smaller_divisors {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) (h30271 : 30271 ∈ P)
    (hp : p ∈ P) (hOut : p ∉ extendedCore)
    (hSmaller : ∀ q ∈ P, q < p → q ∣ p + 1 → q ∈ extendedCore) :
    (p + 1).primeFactors ⊆ ({2, 11, 30271, 127, 241, 1783, 1933} : Finset ℕ) ∧
      (∀ q ∈ ({30271, 127, 241, 1783, 1933} : Finset ℕ), ¬ q * q ∣ p + 1) := by
  have hPlus : extendedCore ⊆ P := Finset.insert_subset h30271 hC
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP (by decide) (by decide) E hm
  constructor
  · intro q hq
    obtain ⟨hqPrime, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases hq2 : q = 2
    · subst q
      decide
    by_cases hq11 : q = 11
    · subst q
      decide
    have hqP := F1 q hqPrime hq2 (by simpa using hq11) p hp hqd
    have hqLt : q < p := by
      have hTwo := two_mul_le hqPrime hq2 (hP p hp).1 (hP p hp).2 hqd
      have := hqPrime.two_le
      omega
    have hqC : q ∈ extendedCore := hSmaller q hqP hqLt hqd
    have uniq (r : ℕ) (hr : r ∈ extendedCore) (hdr : q ∣ r + 1) : False :=
      hOut (F3 q hqPrime hq2 (by simpa using hq11) p hp r (hPlus hr) hqd hdr ▸ hr)
    simp only [extendedCore, core, Finset.mem_insert, Finset.mem_singleton] at hqC
    rcases hqC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · decide
    · exact (hOut (h3 p hp hqd ▸ (by decide : 5 ∈ extendedCore))).elim
    · exact (h5 p hp hqd).elim
    · exact (uniq 223 (by decide) (by decide)).elim
    · exact (uniq 61 (by decide) (by decide)).elim
    · exact (uniq 30271 (by decide) (by decide)).elim
    · exact (F8 61 (by decide) (by decide) (by decide)
        (sixty_one_dvd_eleven_pow_add_one he) p hp hqd).elim
    · decide
    · exact (uniq 1783 (by decide) (by decide)).elim
    · decide
    · exact (uniq 1933 (by decide) (by decide)).elim
    · decide
    · decide
  · intro q hq
    have hqP : q ∈ P := by
      apply hPlus
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
    have hq2 : q ≠ 2 := (hP q hqP).2
    have hq11 : q ∉ ({11} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
    exact F6 q (hP q hqP).1 hq2 hq11 p hp

/-- In the branch with 30271 present, it provides the only source of
43. A least simple prime outside the enlarged core therefore has the
indicated squarefree support away from 2 and 11. -/
theorem least_successor_support {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) (h30271 : 30271 ∈ P)
    (hp : p ∈ P) (hOut : p ∉ extendedCore)
    (hMin : ∀ q ∈ P, q ∉ extendedCore → p ≤ q) :
    (p + 1).primeFactors ⊆ ({2, 11, 30271, 127, 241, 1783, 1933} : Finset ℕ) ∧
      (∀ q ∈ ({30271, 127, 241, 1783, 1933} : Finset ℕ), ¬ q * q ∣ p + 1) := by
  apply successor_support_of_smaller_divisors hP E hm he hC h30271 hp hOut
  intro q hq hlt _
  by_contra hout
  exact (not_lt_of_ge (hMin q hq hout)) hlt

/-- A least simple prime outside the enlarged core below 1500000
belongs to the finite list. -/
theorem least_additional_cases {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) (h30271 : 30271 ∈ P)
    (hno240283 : 240283 ∉ P)
    (hp : p ∈ P) (hOut : p ∉ extendedCore)
    (hMin : ∀ q ∈ P, q ∉ extendedCore → p ≤ q)
    (hLo : 93875 ≤ p) (hHi : p < 1500000) : p ∈ candidates := by
  obtain ⟨hs, hsq⟩ := least_successor_support hP E hm he hC h30271 hp hOut hMin
  obtain ⟨a, ha, b, hb, c, hc, hf⟩ := shape_of_supported_successor (hP 30271 h30271).1 hHi hs hsq
  exact candidate_of_shape (hP p hp).1 hLo hHi (fun eq => hno240283 (eq ▸ hp)) ha hb hc hf

/-- Choose the least additional prime when there is a simple prime outside
the enlarged core below 1500000. -/
theorem exists_least_additional_cases {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P) (h30271 : 30271 ∈ P)
    (hno240283 : 240283 ∉ P) (hLo : ∀ q ∈ P, q ∉ extendedCore → 93875 ≤ q)
    (hex : ∃ q ∈ P, q ∉ extendedCore ∧ q < 1500000) :
    ∃ p ∈ P, p ∉ extendedCore ∧ p ∈ candidates ∧ p < 1500000 ∧
      ∀ q ∈ P, q ∉ extendedCore → p ≤ q := by
  obtain ⟨q, hq, hqout, hqbound⟩ := hex
  let R := P.filter (fun p => p ∉ extendedCore)
  have hR : R.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hqout⟩⟩
  let p := R.min' hR
  obtain ⟨hp, hpout⟩ := Finset.mem_filter.mp (Finset.min'_mem R hR)
  have hmin (r : ℕ) (hr : r ∈ P) (hrout : r ∉ extendedCore) : p ≤ r :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hr, hrout⟩)
  have hhi := (hmin q hq hqout).trans_lt hqbound
  exact ⟨p, hp, hpout, least_additional_cases hP E hm he hC h30271 hno240283
    hp hpout hmin (hLo p hp hpout) hhi, hhi, hmin⟩

/-- Below 524288, the wider sieve leaves only five possibilities. -/
theorem candidate_below_524288 {p : ℕ} (hp : p ∈ candidates) (hbound : p < 524288) :
    p = 117127 ∨ p = 131071 ∨ p = 228223 ∨ p = 493567 ∨ p = 524287 := by
  simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide | exact ((by decide : ¬ _ < 524288) hbound).elim

end OMA.Erdos1052Z11SecondWith30271
