import Erdos1052H2RemainingCases

/-!
# Saturated `z = 97` arithmetic for Erdős 1052, H2

The support lemmas bound the exponent of `2` from known simple-prime
contributions and restrict the prime factors of a small kept parent.
The eleven `bound` lemmas prove strict inequalities between explicit
rationals. The companion `z97_saturated_certificate.py` generates these
inequalities and enumerates the membership cases using exact arithmetic.
The largest of the computed upper bounds is at most 1.999999937212655.

The theorem rows_cover verifies that the eleven rows cover every
membership configuration. Theorem six_impossible derives a contradiction
from the balance equation in row six. The other ten rows still need their
weight bounds connected to the balance equation.
-/


open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

namespace Erdos1052.H2Z97Sources

/-- A verified lower bound for the known simple-prime contributions to `m`. -/
theorem known_two_adic_sum_le {m e : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (d : ℕ → ℕ) (hd : ∀ p ∈ S, 2 ^ d p ∣ p + 1) :
    ∑ p ∈ S, d p ≤ m := by
  have hdivS : 2 ^ (∑ p ∈ S, d p) ∣ ∏ p ∈ S, (p + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ hd
  have hdivP := hdivS.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
  have h97odd : Odd (97 ^ e) := (show Odd (97 : ℕ) by decide).pow
  have h97even : 2 ∣ 1 + 97 ^ e := by
    obtain ⟨k, hk⟩ := h97odd
    exact ⟨k + 1, by omega⟩
  have hdiv : 2 ^ ((∑ p ∈ S, d p) + 1) ∣ 2 ^ (m + 1) * (97 ^ e * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← E, mul_assoc, pow_succ, mul_comm (2 ^ (∑ p ∈ S, d p)) 2]
    exact (mul_dvd_mul h97even hdivP).mul_left _
  have hno_two : ¬ 2 ∣ 97 ^ e * ∏ p ∈ P, p := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 2 ∣ (97 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow h)
    · obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
      exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hdp).symm
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hno_two).pow_left ((∑ p ∈ S, d p) + 1)
  have hpower : 2 ^ ((∑ p ∈ S, d p) + 1) ∣ 2 ^ (m + 1) := hcop.dvd_of_dvd_mul_right hdiv
  have h := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hpower
  omega

/-- In the saturated state, `m ≡ 2 (mod 4)` gives `m ≥ 26`. -/
theorem saturated_two_exponent_ge_26 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hS : saturated ⊆ P) (hm : m % 4 = 2) : 26 ≤ m := by
  let d : ℕ → ℕ := fun p => if p = 3 then 2 else if p ∈ ({7, 103, 1543} : Finset ℕ) then 3
    else if p = 49663 then 9 else 1
  have hd : ∀ p ∈ saturated, 2 ^ d p ∣ p + 1 := by
    intro p hp
    fin_cases hp <;> decide
  have hsum : ∑ p ∈ saturated, d p = 23 := by decide
  have h := known_two_adic_sum_le hP E hS d hd
  rw [hsum] at h
  omega

/-- A small kept parent can only use already known, unclaimed primes besides its
least noncore factor. -/
theorem small_kept_parent_other_factor {m K K' p q r R : ℕ} {P S N : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hS : S ⊆ P) (hR : ∀ s ∈ P, s ∉ S → R ≤ s)
    (hp : p ∈ P) (hpS : p ∉ S) (hq : q ∈ P) (hqd : q ∣ p + 1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrN : r ∉ N) (hrd : r ∣ p + 1) (hqr : q < r)
    (hsmall : p + 1 < 2 * q * max R (q + 1)) :
    r ∈ S ∧ ∀ s ∈ S, ¬ r ∣ s + 1 := by
  obtain ⟨hmem, -, huniq, -, -, -, -, -⟩ := facts hP hK E
  have hrP : r ∈ P := hmem r hr hr2 hrN p hp hrd
  refine ⟨?_, ?_⟩
  · by_contra hrS
    have h2 : 2 ∣ p + 1 := by
      have hodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
      omega
    have h2q := (Nat.coprime_primes Nat.prime_two (hP q hq).1).mpr (hP q hq).2.symm
    have h2r := (Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm
    have hqr' := (Nat.coprime_primes (hP q hq).1 hr).mpr hqr.ne
    have hd := (h2r.mul_left hqr').mul_dvd_of_dvd_of_dvd (h2q.mul_dvd_of_dvd_of_dvd h2 hqd) hrd
    have hge := Nat.le_of_dvd (Nat.succ_pos _) hd
    have hmx := Nat.max_le.mpr ⟨hR r hrP hrS, show q + 1 ≤ r by omega⟩
    have hlt := (Nat.mul_le_mul_left (2 * q) hmx).trans hge
    omega
  · intro s hs hsd
    exact hpS ((huniq r hr hr2 hrN p hp s (hS hs) hrd hsd).symm ▸ hs)



end Erdos1052.H2Z97Sources

namespace Erdos1052.H2Z97SaturatedArithmetic

-- Present [210943]. Absent [].
theorem bound1 :
    ((17179869185 : ℚ) / 17179869184) *
    ((3773075507922571775273744352333525624409237957166570157859261442 : ℚ) / 3773075507922571775273744352333525624409237957166570157859261441) *
    ((55163958654711185161339636564270848123209272512806606715051693674856448 : ℚ) / 55163958609670531914241979906209396807252850653111352838246326413282065) *
    ((8 : ℚ) / 5) *
    ((84501200896 : ℚ) / 67996737749) *
    ((214748364800002147483648 : ℚ) / 214748364699997852516353) *
    ((7892841267200078928412672 : ℚ) / 7847064370299921529356297) *
    ((15312112058368 : ℚ) / 15311803737999) *
    ((31571365068800315713650688 : ℚ) / 31571365068699684286349313) *
    ((11682214400000116822144 : ℚ) / 11682214299999883177857) *
    ((186915430400001869154304 : ℚ) / 186915430299998130845697) *
    ((72523186995200725231869952 : ℚ) / 72523186995099274768130049) *
    ((4641483967692846414839676928 : ℚ) / 4641483967692653585160323073) < 2 := by norm_num

-- Present [317857, 397303]. Absent [210943].
theorem bound2 :
    ((1073741825 : ℚ) / 1073741824) *
    ((3773075507922571775273744352333525624409237957166570157859261442 : ℚ) / 3773075507922571775273744352333525624409237957166570157859261441) *
    ((55163958654711185161339636564270848123209272512806606715051693674856448 : ℚ) / 55163958609670531914241979906209396807252850653111352838246326413282065) *
    ((8 : ℚ) / 5) *
    ((5946608435200059466084352 : ℚ) / 4785146343099952148536569) *
    ((214748364800002147483648 : ℚ) / 214748364699997852516353) *
    ((1552 : ℚ) / 1543) *
    ((83322365542400833223655424 : ℚ) / 83320451686299166795483137) *
    ((31571365068800315713650688 : ℚ) / 31571365068699684286349313) *
    ((11682214400000116822144 : ℚ) / 11682214299999883177857) *
    ((186915430400001869154304 : ℚ) / 186915430299998130845697) *
    ((72523186995200725231869952 : ℚ) / 72523186995099274768130049) *
    ((4641483967692846414839676928 : ℚ) / 4641483967692653585160323073) < 2 := by norm_num

-- Present [317857]. Absent [210943, 397303].
theorem bound3 :
    ((67108865 : ℚ) / 67108864) *
    ((3773075507922571775273744352333525624409237957166570157859261442 : ℚ) / 3773075507922571775273744352333525624409237957166570157859261441) *
    ((55163958654711185161339636564270848123209272512806606715051693674856448 : ℚ) / 55163958609670531914241979906209396807252850653111352838246326413282065) *
    ((8 : ℚ) / 5) *
    ((5946608435200059466084352 : ℚ) / 4785146343099952148536569) *
    ((35184372088832 : ℚ) / 35184271409151) *
    ((214748364800002147483648 : ℚ) / 214748364699997852516353) *
    ((1552 : ℚ) / 1543) *
    ((15312112058368 : ℚ) / 15311803737999) *
    ((31571365068800315713650688 : ℚ) / 31571365068699684286349313) *
    ((11682214400000116822144 : ℚ) / 11682214299999883177857) *
    ((186915430400001869154304 : ℚ) / 186915430299998130845697) *
    ((72523186995200725231869952 : ℚ) / 72523186995099274768130049) *
    ((4641483967692846414839676928 : ℚ) / 4641483967692653585160323073) < 2 := by norm_num

-- Present [397303, 524287, 1048573, 1197367]. Absent [210943, 317857].
theorem bound4 :
    ((1125899906842625 : ℚ) / 1125899906842624) *
    ((3773075507922571775273744352333525624409237957166570157859261442 : ℚ) / 3773075507922571775273744352333525624409237957166570157859261441) *
    ((55163958654711185161339636564270848123209272512806606715051693674856448 : ℚ) / 55163958609670531914241979906209396807252850653111352838246326413282065) *
    ((8 : ℚ) / 5) *
    ((126285460275201262854602752 : ℚ) / 101620329433298983796705667) *
    ((35184372088832 : ℚ) / 35184271409151) *
    ((214748364800002147483648 : ℚ) / 214748364699997852516353) *
    ((7892841267200078928412672 : ℚ) / 7847064370299921529356297) *
    ((83322365542400833223655424 : ℚ) / 83320478098299166795219017) *
    ((31571365068800315713650688 : ℚ) / 31571365068699684286349313) *
    ((11682214400000116822144 : ℚ) / 11682214299999883177857) *
    ((186915430400001869154304 : ℚ) / 186915430299998130845697) *
    ((72523186995200725231869952 : ℚ) / 72523186995099274768130049) *
    ((4641483967692846414839676928 : ℚ) / 4641483967692653585160323073) < 2 := by norm_num

-- Present [397303, 524287, 1048573, 1938253, 3160063]. Absent [210943, 317857, 1197367].
theorem bound5 :
    ((288230376151711745 : ℚ) / 288230376151711744) *
    ((3773075507922571775273744352333525624409237957166570157859261442 : ℚ) / 3773075507922571775273744352333525624409237957166570157859261441) *
    ((55163958654711185161339636564270848123209272512806606715051693674856448 : ℚ) / 55163958609670531914241979906209396807252850653111352838246326413282065) *
    ((8 : ℚ) / 5) *
    ((46414839676928 : ℚ) / 37349421882351) *
    ((35184372088832 : ℚ) / 35184271409151) *
    ((214748364800002147483648 : ℚ) / 214748364699997852516353) *
    ((1973210316800019732103168 : ℚ) / 1961767107099980382328929) *
    ((83322365542400833223655424 : ℚ) / 83320478098299166795219017) *
    ((31571365068800315713650688 : ℚ) / 31571365068699684286349313) *
    ((11682214400000116822144 : ℚ) / 11682214299999883177857) *
    ((186915430400001869154304 : ℚ) / 186915430299998130845697) *
    ((72523186995200725231869952 : ℚ) / 72523186995099274768130049) *
    ((4641483967692846414839676928 : ℚ) / 4641483967692653585160323073) < 2 := by norm_num

-- Present [397303, 524287, 1048573, 1938253, 3178423]. Absent [210943, 317857, 1197367, 3160063].
theorem bound6 :
    ((1125899906842625 : ℚ) / 1125899906842624) *
    ((3773075507922571775273744352333525624409237957166570157859261442 : ℚ) / 3773075507922571775273744352333525624409237957166570157859261441) *
    ((55163958654711185161339636564270848123209272512806606715051693674856448 : ℚ) / 55163958609670531914241979906209396807252850653111352838246326413282065) *
    ((8 : ℚ) / 5) *
    ((46414839676928 : ℚ) / 37349421882351) *
    ((35184372088832 : ℚ) / 35184271409151) *
    ((214748364800002147483648 : ℚ) / 214748364699997852516353) *
    ((765605602918407656056029184 : ℚ) / 761165853478292388341465217) *
    ((83322365542400833223655424 : ℚ) / 83320451686299166795483137) *
    ((31571365068800315713650688 : ℚ) / 31571365068699684286349313) *
    ((11682214400000116822144 : ℚ) / 11682214299999883177857) *
    ((186915430400001869154304 : ℚ) / 186915430299998130845697) *
    ((72523186995200725231869952 : ℚ) / 72523186995099274768130049) *
    ((4641483967692846414839676928 : ℚ) / 4641483967692653585160323073) < 2 := by norm_num

-- Present [397303, 524287, 1048573, 1938253]. Absent [210943, 317857, 1197367, 3160063, 3178423].
theorem bound7 :
    ((1125899906842625 : ℚ) / 1125899906842624) *
    ((3773075507922571775273744352333525624409237957166570157859261442 : ℚ) / 3773075507922571775273744352333525624409237957166570157859261441) *
    ((55163958654711185161339636564270848123209272512806606715051693674856448 : ℚ) / 55163958609670531914241979906209396807252850653111352838246326413282065) *
    ((8 : ℚ) / 5) *
    ((46414839676928 : ℚ) / 37349421882351) *
    ((35184372088832 : ℚ) / 35184271409151) *
    ((214748364800002147483648 : ℚ) / 214748364699997852516353) *
    ((3062422411673630624224116736 : ℚ) / 3044662878156669553371218433) *
    ((83322365542400833223655424 : ℚ) / 83320478098299166795219017) *
    ((31571365068800315713650688 : ℚ) / 31571365068699684286349313) *
    ((11682214400000116822144 : ℚ) / 11682214299999883177857) *
    ((186915430400001869154304 : ℚ) / 186915430299998130845697) *
    ((72523186995200725231869952 : ℚ) / 72523186995099274768130049) *
    ((4641483967692846414839676928 : ℚ) / 4641483967692653585160323073) < 2 := by norm_num

-- Present [397303, 524287, 1048573]. Absent [210943, 317857, 1197367, 1938253].
theorem bound8 :
    ((70368744177665 : ℚ) / 70368744177664) *
    ((3773075507922571775273744352333525624409237957166570157859261442 : ℚ) / 3773075507922571775273744352333525624409237957166570157859261441) *
    ((55163958654711185161339636564270848123209272512806606715051693674856448 : ℚ) / 55163958609670531914241979906209396807252850653111352838246326413282065) *
    ((8 : ℚ) / 5) *
    ((2528051200000025280512 : ℚ) / 2034291099999979657089) *
    ((35184372088832 : ℚ) / 35184271409151) *
    ((214748364800002147483648 : ℚ) / 214748364699997852516353) *
    ((1973210316800019732103168 : ℚ) / 1961767107099980382328929) *
    ((83322365542400833223655424 : ℚ) / 83320451686299166795483137) *
    ((31571365068800315713650688 : ℚ) / 31571365068699684286349313) *
    ((11682214400000116822144 : ℚ) / 11682214299999883177857) *
    ((186915430400001869154304 : ℚ) / 186915430299998130845697) *
    ((72523186995200725231869952 : ℚ) / 72523186995099274768130049) *
    ((4641483967692846414839676928 : ℚ) / 4641483967692653585160323073) < 2 := by norm_num

-- Present [397303, 524287]. Absent [210943, 317857, 1048573].
theorem bound9 :
    ((70368744177665 : ℚ) / 70368744177664) *
    ((3773075507922571775273744352333525624409237957166570157859261442 : ℚ) / 3773075507922571775273744352333525624409237957166570157859261441) *
    ((55163958654711185161339636564270848123209272512806606715051693674856448 : ℚ) / 55163958609670531914241979906209396807252850653111352838246326413282065) *
    ((8 : ℚ) / 5) *
    ((46414839676928 : ℚ) / 37349421882351) *
    ((5207647846400052076478464 : ℚ) / 5207637603099947923623969) *
    ((214748364800002147483648 : ℚ) / 214748364699997852516353) *
    ((7892841267200078928412672 : ℚ) / 7847064370299921529356297) *
    ((83322365542400833223655424 : ℚ) / 83320451686299166795483137) *
    ((31571365068800315713650688 : ℚ) / 31571365068699684286349313) *
    ((11682214400000116822144 : ℚ) / 11682214299999883177857) *
    ((186915430400001869154304 : ℚ) / 186915430299998130845697) *
    ((72523186995200725231869952 : ℚ) / 72523186995099274768130049) *
    ((4641483967692846414839676928 : ℚ) / 4641483967692653585160323073) < 2 := by norm_num

-- Present [397303]. Absent [210943, 317857, 524287].
theorem bound10 :
    ((67108865 : ℚ) / 67108864) *
    ((3773075507922571775273744352333525624409237957166570157859261442 : ℚ) / 3773075507922571775273744352333525624409237957166570157859261441) *
    ((55163958654711185161339636564270848123209272512806606715051693674856448 : ℚ) / 55163958609670531914241979906209396807252850653111352838246326413282065) *
    ((8 : ℚ) / 5) *
    ((46414839676928 : ℚ) / 37349421882351) *
    ((214748364800002147483648 : ℚ) / 214748364699997852516353) *
    ((7892841267200078928412672 : ℚ) / 7847064370299921529356297) *
    ((83322365542400833223655424 : ℚ) / 83320451686299166795483137) *
    ((31571365068800315713650688 : ℚ) / 31571365068699684286349313) *
    ((11682214400000116822144 : ℚ) / 11682214299999883177857) *
    ((186915430400001869154304 : ℚ) / 186915430299998130845697) *
    ((72523186995200725231869952 : ℚ) / 72523186995099274768130049) *
    ((4641483967692846414839676928 : ℚ) / 4641483967692653585160323073) < 2 := by norm_num

-- Present []. Absent [210943, 317857, 397303].
theorem bound11 :
    ((67108865 : ℚ) / 67108864) *
    ((3773075507922571775273744352333525624409237957166570157859261442 : ℚ) / 3773075507922571775273744352333525624409237957166570157859261441) *
    ((55163958654711185161339636564270848123209272512806606715051693674856448 : ℚ) / 55163958609670531914241979906209396807252850653111352838246326413282065) *
    ((8 : ℚ) / 5) *
    ((46414839676928 : ℚ) / 37349421882351) *
    ((35184372088832 : ℚ) / 35184271409151) *
    ((214748364800002147483648 : ℚ) / 214748364699997852516353) *
    ((7892841267200078928412672 : ℚ) / 7847064370299921529356297) *
    ((15312112058368 : ℚ) / 15311803737999) *
    ((31571365068800315713650688 : ℚ) / 31571365068699684286349313) *
    ((11682214400000116822144 : ℚ) / 11682214299999883177857) *
    ((186915430400001869154304 : ℚ) / 186915430299998130845697) *
    ((72523186995200725231869952 : ℚ) / 72523186995099274768130049) *
    ((4641483967692846414839676928 : ℚ) / 4641483967692653585160323073) < 2 := by norm_num


end Erdos1052.H2Z97SaturatedArithmetic

/-!
# Coverage and a balance bound for the saturated `z = 97` case

The membership rows are in the order of `bound1` through `bound11` in
`Erdos1052H2Z97Saturated`. The coverage theorem includes every finite set of
simple primes. The balance lemma applies the accepted `master_gen` after
removing the known simple primes from the set whose weights are to be bounded.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen)

namespace Erdos1052.H2Z97SaturatedCases

open Erdos1052.H2Z97Sources (saturated)

/-- Required and excluded primes for the eleven rational inequalities, in order. -/
def row (i : Fin 11) : Finset ℕ × Finset ℕ :=
  match i.val with
  | 0 => ({210943}, ∅)
  | 1 => ({317857, 397303}, {210943})
  | 2 => ({317857}, {210943, 397303})
  | 3 => ({397303, 524287, 1048573, 1197367}, {210943, 317857})
  | 4 => ({397303, 524287, 1048573, 1938253, 3160063}, {210943, 317857, 1197367})
  | 5 => ({397303, 524287, 1048573, 1938253, 3178423}, {210943, 317857, 1197367, 3160063})
  | 6 => ({397303, 524287, 1048573, 1938253}, {210943, 317857, 1197367, 3160063, 3178423})
  | 7 => ({397303, 524287, 1048573}, {210943, 317857, 1197367, 1938253})
  | 8 => ({397303, 524287}, {210943, 317857, 1048573})
  | 9 => ({397303}, {210943, 317857, 524287})
  | _ => (∅, {210943, 317857, 397303})

def holds (P : Finset ℕ) (i : Fin 11) : Prop :=
  (row i).1 ⊆ P ∧ Disjoint (row i).2 P

/-- Every possible membership set belongs to a row of the certificate. -/
theorem rows_cover (P : Finset ℕ) : ∃ i : Fin 11, holds P i := by
  by_cases a : 210943 ∈ P
  · exact ⟨0, by simp [holds, row, a]⟩
  by_cases b : 317857 ∈ P
  · by_cases c : 397303 ∈ P
    · exact ⟨1, by simp [holds, row, a, b, c, Finset.insert_subset_iff]⟩
    · exact ⟨2, by simp [holds, row, a, b, c]⟩
  by_cases c : 397303 ∈ P
  · by_cases d : 524287 ∈ P
    · by_cases e : 1048573 ∈ P
      · by_cases f : 1197367 ∈ P
        · exact ⟨3, by simp [holds, row, a, b, c, d, e, f, Finset.insert_subset_iff]⟩
        by_cases g : 1938253 ∈ P
        · by_cases h : 3160063 ∈ P
          · exact ⟨4, by simp [holds, row, a, b, c, d, e, f, g, h, Finset.insert_subset_iff]⟩
          by_cases j : 3178423 ∈ P
          · exact ⟨5, by simp [holds, row, a, b, c, d, e, f, g, h, j, Finset.insert_subset_iff]⟩
          · exact ⟨6, by simp [holds, row, a, b, c, d, e, f, g, h, j, Finset.insert_subset_iff]⟩
        · exact ⟨7, by simp [holds, row, a, b, c, d, e, f, g, Finset.insert_subset_iff]⟩
      · exact ⟨8, by simp [holds, row, a, b, c, d, e, Finset.insert_subset_iff]⟩
    · exact ⟨9, by simp [holds, row, a, b, c, d]⟩
  · exact ⟨10, by simp [holds, row, a, b, c]⟩

def known (i : Fin 11) : Finset ℕ := saturated ∪ (row i).1

theorem known_subset {P : Finset ℕ} {i : Fin 11}
    (hs : saturated ⊆ P) (hi : holds P i) : known i ⊆ P :=
  Finset.union_subset hs hi.1

end Erdos1052.H2Z97SaturatedCases

namespace Erdos1052.H2Balance

/-- Apply the weight method to the unknown simple primes `P \\ S`, retaining
exactly the known abundance factors from `S`. -/
theorem master_outside {m K K' : ℕ} {N P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hS : S ⊆ P)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P \ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep : ∀ p ∈ P \ S, ∀ c ∈ P \ S, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N ∪ S → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c) :
    ∃ L : Finset ℕ, L ⊆ P \ S ∧
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N ∪ S) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
        (∏ p ∈ S, (1 + 1 / (p : ℚ))) * ∏ q ∈ L, β q := by
  classical
  let A : ℕ := ∏ p ∈ S, p
  let B : ℕ := ∏ p ∈ S, (p + 1)
  have hA0 : 0 < A := Finset.prod_pos fun p hp => (hP p (hS hp)).1.pos
  have hnew : ∀ c : ℕ, c.Prime → c ∣ K * A → c ∈ N ∪ S := by
    intro c hc hdiv
    rcases hc.dvd_mul.mp hdiv with h | h
    · exact Finset.mem_union_left _ (hK c hc h)
    obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have heq := (Nat.prime_dvd_prime_iff_eq hc (hP p (hS hp)).1).mp hcp
    exact Finset.mem_union_right _ (heq.symm ▸ hp)
  have hfactorA : (∏ p ∈ P \ S, p) * A = ∏ p ∈ P, p :=
    Finset.prod_sdiff hS
  have hfactorB : (∏ p ∈ P \ S, (p + 1)) * B = ∏ p ∈ P, (p + 1) :=
    Finset.prod_sdiff hS
  have hE : (2 ^ m + 1) * (K' * B) * ∏ p ∈ P \ S, (p + 1) =
      2 ^ (m + 1) * (K * A) * ∏ p ∈ P \ S, p := by
    rw [← hfactorB, ← hfactorA] at E
    convert E using 1 <;> ring
  obtain ⟨L, hL, hleaf, hineq⟩ := master_gen
    (fun p hp => hP p (Finset.mem_sdiff.mp hp).1) hnew (Nat.mul_pos hK0 hA0) hE β hB hstep
  have hratio : ((B : ℕ) : ℚ) / ((A : ℕ) : ℚ) = ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
    simp only [A, B, Nat.cast_prod, Nat.cast_add, Nat.cast_one, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p (hS hp)).1.ne_zero
    field_simp
  push_cast at hineq
  rw [mul_div_mul_comm, hratio] at hineq
  exact ⟨L, hL, hleaf, by simpa only [mul_assoc] using hineq⟩

/-- Record the two arbitrary valuations and the squarefree part of an integer
with restricted odd prime factors. -/
theorem supported_product {n z : ℕ} {S : Finset ℕ} (hn : n ≠ 0) (hz2 : z ≠ 2)
    (hdiv : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → p ∈ S)
    (hsq : ∀ p ∈ S, p ≠ 2 → p ≠ z → ¬p * p ∣ n) :
    ∃ T : Finset ℕ, T ⊆ S ∧ (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ p ∣ n) ∧
      n = 2 ^ n.factorization 2 * z ^ n.factorization z * ∏ p ∈ T, p := by
  classical
  let T := n.primeFactors \ ({2, z} : Finset ℕ)
  have hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ p ∣ n := by
    intro p hp
    obtain ⟨hpf, hpc⟩ := Finset.mem_sdiff.mp hp
    have hpc' : p ≠ 2 ∧ p ≠ z := by simpa using hpc
    exact ⟨Nat.prime_of_mem_primeFactors hpf, hpc'.1, hpc'.2,
      Nat.dvd_of_mem_primeFactors hpf⟩
  have hsub : T ⊆ S := fun p hp => hdiv p (hT p hp).1 (hT p hp).2.1 (hT p hp).2.2.1 (hT p hp).2.2.2
  refine ⟨T, hsub, hT, ?_⟩
  have hpow : ∀ p ∈ T, p ^ n.factorization p = p := by
    intro p hp
    obtain ⟨hprime, hp2, hpz, hpd⟩ := hT p hp
    have hp1 := (hprime.dvd_iff_one_le_factorization hn).mp hpd
    have hple : n.factorization p < 2 := by
      by_contra! h
      exact hsq p (hsub hp) hp2 hpz (by
        simpa only [pow_two] using (hprime.pow_dvd_iff_le_factorization hn).mpr h)
    rw [show n.factorization p = 1 by omega, pow_one]
  have hU : n.primeFactors ⊆ insert 2 (insert z T) := by
    intro p hp
    by_cases h2 : p = 2
    · simp [h2]
    by_cases hz : p = z
    · simp [hz]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hp, by simp [h2, hz]⟩))
  have hprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) =
      ∏ p ∈ insert 2 (insert z T), p ^ n.factorization p := by
    refine Finset.prod_subset hU ?_
    intro p _ hp
    have hp0 : n.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hp
    simp [hp0]
  have h2T : 2 ∉ insert z T := by
    intro hp
    rcases Finset.mem_insert.mp hp with a | b
    · exact hz2 a.symm
    · exact (hT 2 b).2.1 rfl
  have hzT : z ∉ T := fun hp => (hT z hp).2.2.1 rfl
  rw [Finset.prod_insert h2T, Finset.prod_insert hzT] at hprod
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  rw [hprod, ← mul_assoc]
  congr 1
  exact Finset.prod_congr rfl hpow

end Erdos1052.H2Balance

namespace Erdos1052.H2Z97SaturatedCases

open Erdos1052.H2Z97Sources (saturated known_two_adic_sum_le)
open Erdos1052.H2Balance (master_outside)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (lower_kill setup5)

private abbrev sixKnown := known (5 : Fin 11)

private theorem sixKnown_eq : sixKnown =
    ({3, 5, 7, 13, 103, 193, 1543, 49663, 397303, 524287, 1048573, 1938253, 3178423} : Finset ℕ) :=
  by decide

/-- Known noncore primes available to divide `q + 1` for a simple prime `q` outside row six. -/
def sixAvailable : Finset ℕ := {1543, 1048573, 1938253, 3178423}

private def sixValuation (p : ℕ) : ℕ :=
  if p = 524287 then 19 else if p = 49663 then 9 else
  if p ∈ ({7, 103, 1543, 397303, 3178423} : Finset ℕ) then 3 else if p = 3 then 2 else 1

private theorem six_exp_ge_50 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hS : sixKnown ⊆ P) : 50 ≤ m := by
  have hd : ∀ p ∈ sixKnown, 2 ^ sixValuation p ∣ p + 1 := by
    intro p hp
    rw [sixKnown_eq] at hp
    fin_cases hp <;> decide
  have hsum : ∑ p ∈ sixKnown, sixValuation p = 50 := by decide
  have h := known_two_adic_sum_le hP E hS sixValuation hd
  rwa [hsum] at h

/-- The exact product of known abundance factors in row six. -/
def sixAbundance : ℚ := 99675109230744482873344 / 49837558761254405998205

private theorem six_product : ∏ p ∈ sixKnown, (1 + 1 / (p : ℚ)) = sixAbundance := by
  rw [sixKnown_eq]
  repeat rw [Finset.prod_insert (by decide)]
  norm_num [sixAbundance]

private theorem six_extra_lower_bound {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hS : sixKnown ⊆ P) : ∀ p ∈ P, p ∉ sixKnown → 12020978 ≤ p := by
  intro p hp hps
  by_contra! hsmall
  apply lower_kill (S := insert p sixKnown) hP (by norm_num) E
  · exact Finset.insert_subset hp hS
  have hle : (p : ℚ) ≤ 12020977 := by exact_mod_cast (show p ≤ 12020977 by omega)
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
  rw [Finset.prod_insert hps, six_product]
  calc
    (2 : ℚ) ≤ (1 + 1 / 12020977) * sixAbundance := by norm_num [sixAbundance]
    _ ≤ _ := by
      gcongr
      norm_num [sixAbundance]

private def sixConsumer (c : ℕ) : ℕ :=
  match c with
  | 3 => 5
  | 7 => 13
  | 13 => 103
  | 193 => 1543
  | 49663 => 397303
  | 524287 => 1048573
  | 103 => 1938253
  | 397303 => 3178423
  | _ => 0

private theorem six_consumed {c : ℕ} (hc : c ∈ sixKnown) (h5 : c ≠ 5) (ha : c ∉ sixAvailable) :
    sixConsumer c ∈ sixKnown ∧ c ∣ sixConsumer c + 1 := by
  rw [sixKnown_eq] at hc
  fin_cases hc <;> first | exact False.elim (h5 rfl) | exact False.elim (ha (by decide)) | decide

/-- A balance reduction for the tightest row. Each remaining leaf has size at least
`12020978`. Its odd prime factors in `q + 1` are `97` and four available known primes. -/
theorem six_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hs : saturated ⊆ P) (hr : holds P (5 : Fin 11))
    (hm : m % 4 = 2) (he : 32 ≤ e) (β : ℕ → ℚ)
    (hB : ∀ p ∈ P \ sixKnown, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep : ∀ p ∈ P \ sixKnown, ∀ c ∈ P \ sixKnown, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({97} : Finset ℕ) ∪ sixKnown →
        c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c) :
    ∃ L : Finset ℕ, L ⊆ P \ sixKnown ∧
      (∀ q ∈ L, 12020978 ≤ q ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 97 ∨ c ∈ sixAvailable) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 50) * (1 + 1 / (97 : ℚ) ^ 32) * sixAbundance *
        ∏ q ∈ L, β q := by
  have hS : sixKnown ⊆ P := known_subset hs hr
  have hK : ∀ c : ℕ, c.Prime → c ∣ 97 ^ e → c ∈ ({97} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
      (hc.dvd_of_dvd_pow hd))
  obtain ⟨L, hL, hLdiv, hineq⟩ := master_outside hP hS hK (by positivity) E β hB hstep
  have huniq := (facts hP hK E).2.2.1
  have h5 := (setup5 hP (by norm_num) (by norm_num) E hm).2.2.1
  refine ⟨L, hL, ?_, ?_⟩
  · intro q hqL
    obtain ⟨hqP, hqS⟩ := Finset.mem_sdiff.mp (hL hqL)
    refine ⟨six_extra_lower_bound hP E hS q hqP hqS, ?_⟩
    intro c hc hc2 hcd
    rcases Finset.mem_union.mp (hLdiv q hqL c hc hc2 hcd) with hc97 | hcS
    · exact Or.inl (Finset.mem_singleton.mp hc97)
    have hc5 : c ≠ 5 := fun heq => h5 q hqP (heq ▸ hcd)
    by_cases ha : c ∈ sixAvailable
    · exact Or.inr ha
    obtain ⟨hcS', hcdiv⟩ := six_consumed hcS hc5 ha
    by_cases hcN : c ∈ ({97} : Finset ℕ)
    · exact Or.inl (Finset.mem_singleton.mp hcN)
    have heq := huniq c hc hc2 hcN q hqP (sixConsumer c) (hS hcS') hcd hcdiv
    exact (hqS (heq.symm ▸ hcS')).elim
  · have h0 : (0 : ℚ) ≤ ∏ q ∈ L, β q := by
      apply Finset.prod_nonneg
      intro q hq
      exact le_trans (by positivity) (hB q (hL hq)).1
    rw [six_product] at hineq
    push_cast at hineq
    have hratio : (1 + (97 : ℚ) ^ e) / 97 ^ e = 1 + 1 / (97 : ℚ) ^ e := by
      field_simp
      ring
    rw [hratio] at hineq
    have hm50 := six_exp_ge_50 hP E hS
    refine hineq.trans ?_
    gcongr
    all_goals norm_num [sixAbundance]

/-- The odd exponent of `2` and the four possible squarefree factors give a
finite-fiber description of each external leaf in row six. -/
theorem six_leaf_shape {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hq : q ∈ P) (hmin : 12020978 ≤ q)
    (hdiv : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 97 ∨ c ∈ sixAvailable) :
    ∃ i j : ℕ, ∃ T : Finset ℕ,
      Odd i ∧ T ⊆ sixAvailable ∧ (∀ r ∈ T, r ∣ q + 1) ∧
      q + 1 = 2 ^ i * 97 ^ j * ∏ r ∈ T, r := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 97 ^ e → c ∈ ({97} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
      (hc.dvd_of_dvd_pow hd))
  obtain ⟨-, -, -, -, -, hsq, -, -⟩ := facts hP hK E
  obtain ⟨T, hTS, hT, hprod⟩ := Erdos1052.H2Balance.supported_product (z := 97)
    (Nat.succ_ne_zero q) (by decide)
    (fun c hc hc2 hc97 hd => (hdiv c hc hc2 hd).resolve_left hc97)
    (fun c hc hc2 hc97 => hsq c (by fin_cases hc <;> norm_num) hc2
      (fun h => hc97 (Finset.mem_singleton.mp h)) q hq)
  refine ⟨(q + 1).factorization 2, (q + 1).factorization 97, T, ?_, hTS,
    fun r hr => (hT r hr).2.2.2, hprod⟩
  have h3q : ¬ 3 ∣ q := by
    intro hd
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hq).1).mp hd
    omega
  have h3q1 : ¬ 3 ∣ q + 1 := by
    intro hd
    have heq := (setup5 hP (by norm_num) (by norm_num) E hm).2.2.2 q hq hd
    omega
  have hqmod : (q + 1) % 3 = 2 := by omega
  have hTmod : ∏ r ∈ T, (r : ZMod 3) = 1 := by
    apply Finset.prod_eq_one
    intro r hr
    have hra := hTS hr
    fin_cases hra <;> decide
  have hcast := congrArg (Nat.cast : ℕ → ZMod 3) hprod
  push_cast at hcast
  rw [show (97 : ZMod 3) = 1 by decide, one_pow, mul_one, hTmod, mul_one] at hcast
  have hadd : ((q + 1 : ℕ) : ZMod 3) = 2 := by
    change ((q + 1 : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3)
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hqmod
  have hadd' : (q : ZMod 3) + 1 = 2 := by simpa only [Nat.cast_add, Nat.cast_one] using hadd
  rw [hadd'] at hcast
  apply Nat.not_even_iff_odd.mp
  intro hev
  obtain ⟨k, hk⟩ := hev
  rw [hk, pow_add, ← mul_pow, show (2 : ZMod 3) * 2 = 1 by decide, one_pow] at hcast
  exact (by decide : (2 : ZMod 3) ≠ 1) hcast


end Erdos1052.H2Z97SaturatedCases

/-!
# Finite sieve in saturated row six for `z = 97`

The cutoffs use divisors of each composite candidate and the fact that the
exponent of `2` is odd. They give the numerical bounds for the exceptional
families in `six_leaf_shape`.
-/

open scoped BigOperators

namespace Erdos1052.H2Z97SaturatedCases

private theorem not_prime_with_divisor {p d : ℕ}
    (hd1 : 1 < d) (hdp : d < p) (hd : d ∣ p) : ¬ p.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

private theorem exponent_tests {p r t j I J C : ℕ}
    (hpC : p < C) (hEq : p + 1 = 2 ^ (2 * t + 1) * 97 ^ j * r)
    (hI : C < 2 ^ (2 * I + 1) * r) (hJ : C < 2 * 97 ^ J * r) : t < I ∧ j < J := by
  have h2 : 2 ≤ 2 ^ (2 * t + 1) := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ 2*t+1 by omega))
  have h97 : 1 ≤ 97 ^ j := Nat.one_le_pow _ _ (by decide)
  constructor
  · by_contra! ht
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2*I+1 ≤ 2*t+1 by omega)
    have hmul := Nat.mul_le_mul_right r (Nat.mul_le_mul hpow h97)
    rw [mul_one, ← hEq] at hmul
    omega
  · by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (97 : ℕ)) hj
    have hmul := Nat.mul_le_mul_right r (Nat.mul_le_mul h2 hpow)
    rw [← hEq] at hmul
    omega

private def compositeCandidates : Finset ℕ := {12640255, 12713983, 15506023, 19157887, 19269631, 25427383, 29205535, 33554335, 33554431, 50561023, 50855935, 58072345, 62024095, 76631551, 77078527, 101709535, 116144695, 134217343, 134217727, 177058561, 203423161, 203423743, 232289383, 308314111, 467288575, 536869375, 536870911, 708234247, 813692647, 813694975, 1233256447, 3254779903, 4933025791}

private def compositeWitness (p : ℕ) : ℕ :=
  match p with
  | 12640255 => 5
  | 12713983 => 19
  | 15506023 => 13
  | 19157887 => 7
  | 19269631 => 31
  | 25427383 => 1951
  | 29205535 => 5
  | 33554335 => 5
  | 33554431 => 31
  | 50561023 => 347
  | 50855935 => 5
  | 58072345 => 5
  | 62024095 => 5
  | 76631551 => 37
  | 77078527 => 17
  | 101709535 => 5
  | 116144695 => 5
  | 134217343 => 13
  | 134217727 => 7
  | 177058561 => 2719
  | 203423161 => 293
  | 203423743 => 37
  | 232289383 => 19
  | 308314111 => 7
  | 467288575 => 5
  | 536869375 => 5
  | 536870911 => 233
  | 708234247 => 7
  | 813692647 => 229
  | 813694975 => 5
  | 1233256447 => 823
  | 3254779903 => 33023
  | 4933025791 => 1759
  | _ => 1

private theorem composite_of_witness (p : ℕ) (h1 : 1 < compositeWitness p)
    (h2 : compositeWitness p < p) (hd : compositeWitness p ∣ p) : ¬p.Prime :=
  not_prime_with_divisor h1 h2 hd

private theorem composite_checked {p : ℕ} (hp : p ∈ compositeCandidates) : ¬ p.Prime := by
  fin_cases hp
  all_goals apply composite_of_witness
  all_goals decide

/-- Small pure-shape candidates with factor `1543`. -/
theorem cutoff_1543 {p i j : ℕ}
    (hp : p.Prime) (_hmin : 12020978 ≤ p) (hi : Odd i)
    (hEq : p + 1 = 2 ^ i * 97 ^ j * 1543) : p = 29036173 ∨ 200000000 ≤ p := by
  by_cases hC : p < 200000000
  · obtain ⟨t, rfl⟩ := hi
    obtain ⟨ht, hj⟩ := exponent_tests (I := 8) (J := 3) hC hEq (by decide) (by decide)
    interval_cases t <;> interval_cases j
    all_goals norm_num at hEq
    all_goals
      first
      | omega
      | have hmem : p ∈ compositeCandidates := by
          simp only [compositeCandidates, Finset.mem_insert, Finset.mem_singleton]
          omega
        exact ((composite_checked hmem) hp).elim
  · exact Or.inr (by omega)


/-- Small pure-shape candidates with factor `1048573`. -/
theorem cutoff_1048573 {p i j : ℕ}
    (hp : p.Prime) (_hmin : 12020978 ≤ p) (hi : Odd i)
    (hEq : p + 1 = 2 ^ i * 97 ^ j * 1048573) : 2000000000 ≤ p := by
  by_cases hC : p < 2000000000
  · obtain ⟨t, rfl⟩ := hi
    obtain ⟨ht, hj⟩ := exponent_tests (I := 5) (J := 2) hC hEq (by decide) (by decide)
    interval_cases t <;> interval_cases j
    all_goals norm_num at hEq
    all_goals
      first
      | omega
      | have hmem : p ∈ compositeCandidates := by
          simp only [compositeCandidates, Finset.mem_insert, Finset.mem_singleton]
          omega
        exact ((composite_checked hmem) hp).elim
  · omega


/-- Small pure-shape candidates with factor `1938253`. -/
theorem cutoff_1938253 {p i j : ℕ}
    (hp : p.Prime) (_hmin : 12020978 ≤ p) (hi : Odd i)
    (hEq : p + 1 = 2 ^ i * 97 ^ j * 1938253) : 240000000 ≤ p := by
  by_cases hC : p < 240000000
  · obtain ⟨t, rfl⟩ := hi
    obtain ⟨ht, hj⟩ := exponent_tests (I := 3) (J := 1) hC hEq (by decide) (by decide)
    interval_cases t <;> interval_cases j
    all_goals norm_num at hEq
    all_goals
      first
      | omega
      | have hmem : p ∈ compositeCandidates := by
          simp only [compositeCandidates, Finset.mem_insert, Finset.mem_singleton]
          omega
        exact ((composite_checked hmem) hp).elim
  · omega


/-- Small pure-shape candidates with factor `3178423`. -/
theorem cutoff_3178423 {p i j : ℕ}
    (hp : p.Prime) (_hmin : 12020978 ≤ p) (hi : Odd i)
    (hEq : p + 1 = 2 ^ i * 97 ^ j * 3178423) : 400000000 ≤ p := by
  by_cases hC : p < 400000000
  · obtain ⟨t, rfl⟩ := hi
    obtain ⟨ht, hj⟩ := exponent_tests (I := 3) (J := 1) hC hEq (by decide) (by decide)
    interval_cases t <;> interval_cases j
    all_goals norm_num at hEq
    all_goals
      first
      | omega
      | have hmem : p ∈ compositeCandidates := by
          simp only [compositeCandidates, Finset.mem_insert, Finset.mem_singleton]
          omega
        exact ((composite_checked hmem) hp).elim
  · omega


/-- Small pure-shape candidates with factor `29036173`. -/
theorem cutoff_29036173 {p i j : ℕ}
    (hp : p.Prime) (_hmin : 12020978 ≤ p) (hi : Odd i)
    (hEq : p + 1 = 2 ^ i * 97 ^ j * 29036173) : 500000000 ≤ p := by
  by_cases hC : p < 500000000
  · obtain ⟨t, rfl⟩ := hi
    obtain ⟨ht, hj⟩ := exponent_tests (I := 2) (J := 1) hC hEq (by decide) (by decide)
    interval_cases t <;> interval_cases j
    all_goals norm_num at hEq
    all_goals
      first
      | omega
      | have hmem : p ∈ compositeCandidates := by
          simp only [compositeCandidates, Finset.mem_insert, Finset.mem_singleton]
          omega
        exact ((composite_checked hmem) hp).elim
  · omega


/-- Lowest range of the regular fiber with exponent `0` of `97`. -/
theorem regular_floor_0 {p i : ℕ}
    (hp : p.Prime) (_hmin : 12020978 ≤ p) (hi : Odd i)
    (hEq : p + 1 = 2 ^ i * 97 ^ 0) : 31 ≤ i := by
  by_cases hI : i < 31
  · obtain ⟨t, rfl⟩ := hi
    have ht : t < 15 := by omega
    interval_cases t
    all_goals norm_num at hEq
    all_goals
      first
      | omega
      | have hmem : p ∈ compositeCandidates := by
          simp only [compositeCandidates, Finset.mem_insert, Finset.mem_singleton]
          omega
        exact ((composite_checked hmem) hp).elim
  · omega


/-- Lowest range of the regular fiber with exponent `1` of `97`. -/
theorem regular_floor_1 {p i : ℕ}
    (hp : p.Prime) (_hmin : 12020978 ≤ p) (hi : Odd i)
    (hEq : p + 1 = 2 ^ i * 97 ^ 1) : 27 ≤ i := by
  by_cases hI : i < 27
  · obtain ⟨t, rfl⟩ := hi
    have ht : t < 13 := by omega
    interval_cases t
    all_goals norm_num at hEq
    all_goals
      first
      | omega
      | have hmem : p ∈ compositeCandidates := by
          simp only [compositeCandidates, Finset.mem_insert, Finset.mem_singleton]
          omega
        exact ((composite_checked hmem) hp).elim
  · omega


/-- Lowest range of the regular fiber with exponent `2` of `97`. -/
theorem regular_floor_2 {p i : ℕ}
    (hp : p.Prime) (_hmin : 12020978 ≤ p) (hi : Odd i)
    (hEq : p + 1 = 2 ^ i * 97 ^ 2) : 21 ≤ i := by
  by_cases hI : i < 21
  · obtain ⟨t, rfl⟩ := hi
    have ht : t < 10 := by omega
    interval_cases t
    all_goals norm_num at hEq
    all_goals
      first
      | omega
      | have hmem : p ∈ compositeCandidates := by
          simp only [compositeCandidates, Finset.mem_insert, Finset.mem_singleton]
          omega
        exact ((composite_checked hmem) hp).elim
  · omega


/-- Lowest range of the regular fiber with exponent `3` of `97`. -/
theorem regular_floor_3 {p i : ℕ}
    (hp : p.Prime) (_hmin : 12020978 ≤ p) (hi : Odd i)
    (hEq : p + 1 = 2 ^ i * 97 ^ 3) : p = 116822143 ∨ 11 ≤ i := by
  by_cases hI : i < 11
  · obtain ⟨t, rfl⟩ := hi
    have ht : t < 5 := by omega
    interval_cases t
    all_goals norm_num at hEq
    all_goals
      first
      | omega
      | have hmem : p ∈ compositeCandidates := by
          simp only [compositeCandidates, Finset.mem_insert, Finset.mem_singleton]
          omega
        exact ((composite_checked hmem) hp).elim
  · exact Or.inr (by omega)


/-- Lowest range of the regular fiber with exponent `4` of `97`. -/
theorem regular_floor_4 {p i : ℕ}
    (hp : p.Prime) (_hmin : 12020978 ≤ p) (hi : Odd i)
    (hEq : p + 1 = 2 ^ i * 97 ^ 4) : 5 ≤ i := by
  by_cases hI : i < 5
  · obtain ⟨t, rfl⟩ := hi
    have ht : t < 2 := by omega
    interval_cases t
    all_goals norm_num at hEq
    all_goals
      first
      | omega
      | have hmem : p ∈ compositeCandidates := by
          simp only [compositeCandidates, Finset.mem_insert, Finset.mem_singleton]
          omega
        exact ((composite_checked hmem) hp).elim
  · omega


end Erdos1052.H2Z97SaturatedCases

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (fiber_bound zleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (fiber_split)

namespace Erdos1052.H2Z97SaturatedCases

private def defaultWeight (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def fiberUpper (u : ℕ) : ℚ := (u : ℚ) / ((u : ℚ) - 2)

private theorem fiber_from {u k : ℕ} {Q : Finset ℕ} (hk : 1 ≤ k) (hu : 3 ≤ 2 ^ (k - 1) * u)
    (hQ : ∀ p ∈ Q, ∃ i, k ≤ i ∧ p + 1 = 2 ^ i * u) :
    ∏ p ∈ Q, defaultWeight p ≤ fiberUpper (2 ^ (k - 1) * u) := by
  apply fiber_bound hu
  intro p hp
  obtain ⟨i, hi, heq⟩ := hQ p hp
  refine ⟨i - (k - 1), by omega, ?_⟩
  rw [heq, ← mul_assoc, ← pow_add, show i - (k - 1) + (k - 1) = i by omega]

private def regularFiberUpper (j : ℕ) : ℚ :=
  match j with
  | 0 => fiberUpper (2 ^ 30)
  | 1 => fiberUpper (2 ^ 26 * 97)
  | 2 => fiberUpper (2 ^ 20 * 97 ^ 2)
  | 3 => defaultWeight 116822143 * fiberUpper (2 ^ 10 * 97 ^ 3)
  | 4 => fiberUpper (2 ^ 4 * 97 ^ 4)
  | _ => (97 : ℚ) ^ 5 / ((97 : ℚ) ^ 5 - 3)

/-- Bound the product of all weights from the pure `2^i 97^j - 1` fibers in row six. -/
theorem six_regular_bound {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime ∧ 12020978 ≤ p)
    (hshape : ∀ p ∈ Q, ∃ i j : ℕ, Odd i ∧ p + 1 = 2 ^ i * 97 ^ j) :
    ∏ p ∈ Q, defaultWeight p ≤ (1000000025 : ℚ) / 1000000000 := by
  classical
  choose! I J hIJ using hshape
  let g (p : ℕ) := min 5 (J p)
  have hmap (p : ℕ) (_hp : p ∈ Q) : g p ∈ Finset.range 6 := Finset.mem_range.mpr (by
    have := min_le_left 5 (J p)
    exact Nat.lt_succ_of_le this)
  have hlow {j : ℕ} (hj : j < 5) {p : ℕ} (hp : p ∈ Q.filter (fun p => g p = j)) :
      p ∈ Q ∧ Odd (I p) ∧ p + 1 = 2 ^ I p * 97 ^ j := by
    obtain ⟨hp, hg⟩ := Finset.mem_filter.mp hp
    have hJ : J p = j := by
      change min 5 (J p) = j at hg
      omega
    exact ⟨hp, (hIJ p hp).1, by simpa only [hJ] using (hIJ p hp).2⟩
  have hlowFiber {j k : ℕ} (hj : j < 5) (hk : 1 ≤ k) (hu : 3 ≤ 2 ^ (k - 1) * 97 ^ j)
      (hf : ∀ p i, p.Prime → 12020978 ≤ p → Odd i → p + 1 = 2 ^ i * 97 ^ j → k ≤ i) :
      ∏ p ∈ Q.filter (fun p => g p = j), defaultWeight p ≤ fiberUpper (2 ^ (k-1) * 97 ^ j) := by
    apply fiber_from hk hu
    intro p hp
    obtain ⟨hpQ, hI, hE⟩ := hlow hj hp
    exact ⟨I p, hf p (I p) (hQ p hpQ).1 (hQ p hpQ).2 hI hE, hE⟩
  have hprod : ∏ p ∈ Q, defaultWeight p ≤ ∏ j ∈ Finset.range 6, regularFiberUpper j := by
    rw [← Finset.prod_fiberwise_of_maps_to hmap]
    refine Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun p hp => ?_) ?_
    · have := (hQ p (Finset.mem_filter.mp hp).1).2
      have hq : (1 : ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      exact div_nonneg (by positivity) (sub_nonneg.mpr hq)
    intro j hj
    have hj6 : j < 6 := Finset.mem_range.mp hj
    interval_cases j
    · exact hlowFiber (j:=0) (k:=31) (by decide) (by decide) (by decide) fun _ _ => regular_floor_0
    · exact hlowFiber (j:=1) (k:=27) (by decide) (by decide) (by decide) fun _ _ => regular_floor_1
    · exact hlowFiber (j:=2) (k:=21) (by decide) (by decide) (by decide) fun _ _ => regular_floor_2
    · apply fiber_split (u0 := 97^3) (k0 := 10) (q0 := 116822143) (by decide) (by decide)
      · intro p hp
        obtain ⟨_, hi, hE⟩ := hlow (j:=3) (by decide) hp
        exact ⟨I p, by obtain ⟨k, hk⟩ := hi; omega, hE⟩
      · intro p hp k _ hk hpk
        obtain ⟨hpQ, hi, hE⟩ := hlow (j:=3) (by decide) hp
        have hpow : (2 : ℕ) ^ I p = (2 : ℕ) ^ k := Nat.eq_of_mul_eq_mul_right (by decide : 0 < (97 : ℕ)^3)
          (hE.symm.trans hpk)
        have heq := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hpow
        exact (regular_floor_3 (hQ p hpQ).1 (hQ p hpQ).2 hi hE).resolve_right (by omega)
    · exact hlowFiber (j:=4) (k:=5) (by decide) (by decide) (by decide) fun _ _ => regular_floor_4
    · apply zleaf_bound (z := 97) (by decide) 5 (by decide)
      intro p hp
      obtain ⟨hp, hp5⟩ := Finset.mem_filter.mp hp
      change min 5 (J p) = 5 at hp5
      exact ⟨I p, J p, by obtain ⟨k, hk⟩ := (hIJ p hp).1; omega, by omega, (hIJ p hp).2⟩
  refine hprod.trans ?_
  norm_num [Finset.prod_range_succ, regularFiberUpper, fiberUpper, defaultWeight]


open Erdos1052.H2Balance (master_outside)
open Erdos1052.H2Z97Sources (saturated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts B_anti B_nonneg one_add_le_B)

private def specialWeight : ℚ := (1 + 1 / (29036173 : ℚ)) * defaultWeight 500000000

private def sixWeight (p : ℕ) : ℚ :=
  if p = 29036173 then specialWeight else defaultWeight p

private theorem sixWeight_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ sixWeight p ∧ sixWeight p ≤ defaultWeight p := by
  by_cases h : p = 29036173
  · subst p
    norm_num [sixWeight, specialWeight, defaultWeight]
  · simpa [sixWeight, h, defaultWeight] using one_add_le_B hp

private theorem small_singleton {p i j c : ℕ} {T : Finset ℕ}
    (hi : Odd i) (hT : T ⊆ sixAvailable) (hc : c ∈ T)
    (hEq : p + 1 = 2 ^ i * 97 ^ j * ∏ r ∈ T, r) (hsmall : p < 2000000000) : T = {c} := by
  apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hc)
  intro r hr
  by_contra! hn
  have hne : r ≠ c := fun h => hn (Finset.mem_singleton.mpr h)
  have hcr : 2000000000 < 2 * (c * r) := by
    have hc' := hT hc
    have hr' := hT hr
    fin_cases hc' <;> fin_cases hr' <;> omega
  have hsub : ({c, r} : Finset ℕ) ⊆ T := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  have hD := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => r) hsub
  rw [Finset.prod_pair hne.symm] at hD
  have hpos : 0 < ∏ r ∈ T, r := Finset.prod_pos fun r hr => by
    have hr' := hT hr
    fin_cases hr' <;> decide
  have hpow : 2 ≤ 2 ^ i * 97 ^ j := by
    have hi1 : 1 ≤ i := by obtain ⟨k, hk⟩ := hi; omega
    have h2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi1
    simpa using Nat.mul_le_mul h2 (Nat.one_le_pow j 97 (by decide))
  have hprod := Nat.mul_le_mul hpow (Nat.le_of_dvd hpos hD)
  rw [← hEq] at hprod
  omega

private def exceptionalUpper (c : ℕ) : ℚ :=
  match c with
  | 1543 => specialWeight
  | 1048573 => defaultWeight 2000000000
  | 1938253 => defaultWeight 240000000
  | _ => defaultWeight 400000000

private theorem special_upper {p i j c : ℕ} {T : Finset ℕ}
    (hp : p.Prime) (hmin : 12020978 ≤ p) (hi : Odd i) (hT : T ⊆ sixAvailable) (hc : c ∈ T)
    (hEq : p + 1 = 2 ^ i * 97 ^ j * ∏ r ∈ T, r) : sixWeight p ≤ exceptionalUpper c := by
  have hb := (sixWeight_bounds hp.two_le).2
  have hc' := hT hc
  by_cases hsmall : p < 2000000000
  · rw [small_singleton hi hT hc hEq hsmall, Finset.prod_singleton] at hEq
    fin_cases hc'
    · rcases cutoff_1543 hp hmin hi hEq with rfl | hfar
      · simp [sixWeight, exceptionalUpper]
      · exact (hb.trans (B_anti (by decide) hfar)).trans (by
          norm_num [exceptionalUpper, specialWeight, defaultWeight])
    · exact hb.trans (B_anti (by decide) (cutoff_1048573 hp hmin hi hEq))
    · exact hb.trans (B_anti (by decide) (cutoff_1938253 hp hmin hi hEq))
    · exact hb.trans (B_anti (by decide) (cutoff_3178423 hp hmin hi hEq))
  · have hfar : 2000000000 ≤ p := by omega
    refine (hb.trans (B_anti (by decide) hfar)).trans ?_
    fin_cases hc' <;> norm_num [exceptionalUpper, specialWeight, defaultWeight]

/-- These estimates give a contradiction in row six once every external simple
prime supplying `29036173` is shown to be at least `500000000`. -/
theorem six_impossible_of_source_floor {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hs : saturated ⊆ P) (hr : holds P (5 : Fin 11)) (hm : m % 4 = 2) (he : 32 ≤ e)
    (hsource : ∀ p ∈ P \ known (5 : Fin 11), 29036173 ∈ P → 29036173 ∣ p + 1 → 500000000 ≤ p) : False := by
  classical
  have hB : ∀ p ∈ P \ known (5 : Fin 11),
      1 + 1 / (p : ℚ) ≤ sixWeight p ∧ sixWeight p ≤ defaultWeight p :=
    fun p hp => sixWeight_bounds (hP p (Finset.mem_sdiff.mp hp).1).1.two_le
  have hstep : ∀ p ∈ P \ known (5 : Fin 11), ∀ c ∈ P \ known (5 : Fin 11), c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({97} : Finset ℕ) ∪ known (5 : Fin 11) →
        c' ∣ p + 1 → c ≤ c') →
      sixWeight c ≠ defaultWeight c → (1 + 1 / (c : ℚ)) * sixWeight p ≤ sixWeight c := by
    intro p hp c hcP hdiv _ hneq
    by_cases hc : c = 29036173
    · subst c
      have hfar := hsource p hp (Finset.mem_sdiff.mp hcP).1 hdiv
      have hpe : p ≠ 29036173 := by omega
      rw [show sixWeight p = defaultWeight p by simp [sixWeight, hpe], show sixWeight 29036173 = specialWeight by rfl]
      exact mul_le_mul_of_nonneg_left (B_anti (by decide) hfar) (by positivity)
    · exact (hneq (by simp [sixWeight, hc])).elim
  obtain ⟨L, hL, hLdata, hineq⟩ := six_balance hP E hs hr hm he sixWeight hB hstep
  have hshape p hp := six_leaf_shape hP E hm (Finset.mem_sdiff.mp (hL hp)).1 (hLdata p hp).1 (hLdata p hp).2
  choose! I J T hT using hshape
  let R := L.filter (fun p => T p = ∅)
  let X := L.filter (fun p => ¬T p = ∅)
  have hR : ∏ p ∈ R, sixWeight p ≤ (1000000025 : ℚ) / 1000000000 := by
    refine (Finset.prod_le_prod (f := sixWeight) ?_ ?_).trans (six_regular_bound ?_ ?_)
    · intro p hp
      have hpL := (Finset.mem_filter.mp hp).1
      exact le_trans (by positivity) (hB p (hL hpL)).1
    · intro p hp
      exact (hB p (hL (Finset.mem_filter.mp hp).1)).2
    · intro p hp
      have hpL := (Finset.mem_filter.mp hp).1
      exact ⟨(hP p (Finset.mem_sdiff.mp (hL hpL)).1).1, (hLdata p hpL).1⟩
    · intro p hp
      obtain ⟨hpL, hempty⟩ := Finset.mem_filter.mp hp
      exact ⟨I p, J p, (hT p hpL).1, by simpa [hempty] using (hT p hpL).2.2.2⟩
  have hpick : ∀ p ∈ X, ∃ r, r ∈ T p := fun p hp => Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hp).2
  choose! pick hpick using hpick
  have hK : ∀ c : ℕ, c.Prime → c ∣ 97 ^ e → c ∈ ({97} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  have available_props (c : ℕ) (hc : c ∈ sixAvailable) : c.Prime ∧ c ≠ 2 ∧ c ∉ ({97} : Finset ℕ) := by
    fin_cases hc <;> norm_num
  have hInj : ∀ p ∈ X, ∀ p' ∈ X, pick p = pick p' → p = p' := by
    intro p hp p' hp' heq
    have a := (Finset.mem_filter.mp hp).1
    have b := (Finset.mem_filter.mp hp').1
    have hc := (hT p a).2.1 (hpick p hp)
    exact (facts hP hK E).2.2.1 (pick p)
      (available_props _ hc).1 (available_props _ hc).2.1 (available_props _ hc).2.2
      p (Finset.mem_sdiff.mp (hL a)).1 p' (Finset.mem_sdiff.mp (hL b)).1
      ((hT p a).2.2.1 _ (hpick p hp)) (heq.symm ▸ (hT p' b).2.2.1 _ (hpick p' hp'))
  have hX : ∏ p ∈ X, sixWeight p ≤ ∏ c ∈ sixAvailable, exceptionalUpper c := by
    have hSub : X.image pick ⊆ sixAvailable := by
      intro c hc
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
      exact (hT p (Finset.mem_filter.mp hp).1).2.1 (hpick p hp)
    calc
      _ ≤ ∏ p ∈ X, exceptionalUpper (pick p) := by
        apply Finset.prod_le_prod
        · intro p hp
          exact le_trans (by positivity) (hB p (hL (Finset.mem_filter.mp hp).1)).1
        · intro p hp
          have a := (Finset.mem_filter.mp hp).1
          obtain ⟨hi, hsub, _, heq⟩ := hT p a
          exact special_upper (hP p (Finset.mem_sdiff.mp (hL a)).1).1 (hLdata p a).1 hi hsub (hpick p hp) heq
      _ = ∏ c ∈ X.image pick, exceptionalUpper c := (Finset.prod_image hInj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hSub
        (fun c hc => by have := hSub hc; fin_cases this <;> norm_num [exceptionalUpper, specialWeight, defaultWeight])
        (fun c hc _ => by fin_cases hc <;> norm_num [exceptionalUpper, specialWeight, defaultWeight])
  have hsplit : (∏ p ∈ R, sixWeight p) * ∏ p ∈ X, sixWeight p = ∏ p ∈ L, sixWeight p :=
    Finset.prod_filter_mul_prod_filter_not L (fun p => T p = ∅) _
  rw [← hsplit] at hineq
  have hnonneg : 0 ≤ ∏ p ∈ X, sixWeight p := Finset.prod_nonneg fun p hp =>
    le_trans (by positivity) (hB p (hL (Finset.mem_filter.mp hp).1)).1
  have hfinal : (1 + 1 / (2 : ℚ) ^ 50) * (1 + 1 / (97 : ℚ) ^ 32) * sixAbundance *
      ((1000000025 : ℚ) / 1000000000 * ∏ c ∈ sixAvailable, exceptionalUpper c) < 2 := by
    norm_num [sixAbundance, sixAvailable, exceptionalUpper, specialWeight, defaultWeight, Finset.prod_insert]
  have hproduct := mul_le_mul hR hX hnonneg (show 0 ≤ (1000000025 : ℚ) / 1000000000 by norm_num)
  have hA : 0 ≤ sixAbundance := by norm_num [sixAbundance]
  exact (not_le_of_gt hfinal) (hineq.trans (mul_le_mul_of_nonneg_left hproduct (mul_nonneg (by positivity) hA)))


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem six_source_floor {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hs : saturated ⊆ P) (hm : m % 4 = 2) (p : ℕ) (hp : p ∈ P \ known (5 : Fin 11))
    (hq : 29036173 ∈ P) (hqd : 29036173 ∣ p + 1) : 500000000 ≤ p := by
  by_contra! hsmall
  obtain ⟨hpP, hpS⟩ := Finset.mem_sdiff.mp hp
  have hK : ∀ c : ℕ, c.Prime → c ∣ 97 ^ e → c ∈ ({97} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
      (hc.dvd_of_dvd_pow hd))
  obtain ⟨-, -, huniq, -, -, hsq, -, -⟩ := facts hP hK E
  obtain ⟨-, -, hfive, hthree⟩ := setup5 hP (by norm_num) (by norm_num) E hm
  have h3 : ¬ 3 ∣ p + 1 := fun h => hpS ((hthree p hpP h).symm ▸ (by decide : 5 ∈ known (5 : Fin 11)))
  have h2 : 2 ∣ p + 1 :=
    ((hP p hpP).1.odd_of_ne_two (hP p hpP).2).add_one.two_dvd
  obtain ⟨M, hM⟩ := hqd
  have hM0 : M ≠ 0 := by
    intro h
    rw [h, mul_zero] at hM
    exact Nat.succ_ne_zero p hM
  have hsupport : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ M → c = 97 := by
    intro c hc hc2 hcd
    by_contra h97
    have hcq : c ≠ 29036173 := by
      intro h
      subst c
      apply hsq 29036173 (hP _ hq).1 (by decide) (by decide) p hpP
      rw [hM]
      exact mul_dvd_mul_left _ hcd
    have hcP : c ∣ p + 1 := hM.symm ▸ hcd.mul_left 29036173
    have h2q := (Nat.coprime_primes Nat.prime_two (hP _ hq).1).mpr (by decide)
    have h2c := (Nat.coprime_primes Nat.prime_two hc).mpr hc2.symm
    have hqc := (Nat.coprime_primes (hP _ hq).1 hc).mpr hcq.symm
    have hd := (h2c.mul_left hqc).mul_dvd_of_dvd_of_dvd (h2q.mul_dvd_of_dvd_of_dvd h2 ⟨M,hM⟩) hcP
    have hle := Nat.le_of_dvd (Nat.succ_pos p) hd
    change 58072346 * c ≤ p + 1 at hle
    have hc8 : c < 9 := by
      by_contra! hc9
      have hbad : 522651114 ≤ 500000000 :=
        (Nat.mul_le_mul_left 58072346 hc9).trans (hle.trans (Nat.succ_le_of_lt hsmall))
      exact (by decide : ¬ 522651114 ≤ 500000000) hbad
    have hcsmall : c = 3 ∨ c = 5 ∨ c = 7 := by
      clear * - hc hc2 hc8
      interval_cases c <;> first | decide | (norm_num at hc; done) | exact (hc2 rfl).elim
    rcases hcsmall with rfl | rfl | rfl
    · exact h3 hcP
    · exact hfive p hpP hcP
    · have h13 := hs (show 13 ∈ saturated by decide)
      have h_eq := huniq 7 (by norm_num) (by decide) (by decide) p hpP 13 h13 hcP (by decide)
      exact hpS (h_eq.symm ▸ (by decide : 13 ∈ known (5 : Fin 11)))
  obtain ⟨i, j, hshape⟩ := two_pow_mul_pow_of_odd_primes_eq hM0 hsupport
  have hEq : p + 1 = 2 ^ i * 97 ^ j * 29036173 := by
    rw [hM, hshape, mul_comm]
  have h3p : ¬ 3 ∣ p := by
    intro hd
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hpP).1).mp hd
    exact hpS (heq ▸ (by decide : 3 ∈ known (5 : Fin 11)))
  have hpmod : (p + 1) % 3 = 2 := by
    clear * - h3 h3p
    omega
  have hadd : ((p + 1 : ℕ) : ZMod 3) = 2 := by
    change ((p + 1 : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3)
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hpmod
  rw [hEq] at hadd
  push_cast at hadd
  rw [show (97 : ZMod 3) = 1 by decide, show (29036173 : ZMod 3) = 1 by decide,
    one_pow, mul_one, mul_one] at hadd
  have hi : Odd i := by
    apply Nat.not_even_iff_odd.mp
    intro hev
    obtain ⟨k, hk⟩ := hev
    rw [hk, pow_add, ← mul_pow, show (2 : ZMod 3) * 2 = 1 by decide, one_pow] at hadd
    exact (by decide : (1 : ZMod 3) ≠ 2) hadd
  have hpmin : 12020978 ≤ p := by
    apply Nat.le_of_succ_le_succ
    exact (by decide : 12020979 ≤ 29036173).trans (Nat.le_of_dvd (Nat.succ_pos p) ⟨M, hM⟩)
  exact (not_le_of_gt hsmall) (cutoff_29036173 (hP p hpP).1 hpmin hi hEq)

/-- The sixth, tightest row of the saturated certificate is impossible. -/
theorem six_impossible {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hs : saturated ⊆ P) (hr : holds P (5 : Fin 11))
    (hm : m % 4 = 2) (he : 32 ≤ e) : False :=
  six_impossible_of_source_floor hP E hs hr hm he (six_source_floor hP E hs hm)


end Erdos1052.H2Z97SaturatedCases

namespace Erdos1052.H2Z97SaturatedCases

open scoped BigOperators
open Erdos1052.H2Z97Sources (saturated)

/-- The balance leaves only ten rows of the saturated certificate. -/
theorem holds_remaining_row {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hs : saturated ⊆ P) (hm : m % 4 = 2) (he : 32 ≤ e) :
    ∃ i : Fin 11, i ≠ 5 ∧ holds P i := by
  obtain ⟨i, hi⟩ := rows_cover P
  refine ⟨i, ?_, hi⟩
  intro h
  subst i
  exact six_impossible hP E hs hi hm he

end Erdos1052.H2Z97SaturatedCases

namespace Erdos1052.H2Z97SaturatedCases

open scoped BigOperators
open Erdos1052.H2Z97Sources (saturated known_two_adic_sum_le)

private def sourceValuation (p : ℕ) : ℕ :=
  if p = 3 then 2 else if p = 49663 then 9 else if p = 524287 then 19 else
  if p ∈ ({210943, 3160063} : Finset ℕ) then 11 else
  if p ∈ ({7, 103, 1543, 397303, 1197367, 3178423} : Finset ℕ) then 3 else 1

private def sourcePrimes : Finset ℕ :=
  {3, 5, 7, 13, 103, 193, 1543, 49663, 210943, 317857, 397303, 524287, 1048573,
    1197367, 1938253, 3160063, 3178423}

private theorem known_primes (i : Fin 11) : known i ⊆ sourcePrimes := by
  fin_cases i <;> decide

private theorem source_valuations (p : ℕ) (hp : p ∈ sourcePrimes) :
    2 ^ sourceValuation p ∣ p + 1 := by
  fin_cases hp <;> decide

private def valuationSum (i : Fin 11) : ℕ :=
  match i.val with
  | 0 => 34
  | 1 => 27
  | 2 => 24
  | 3 => 49
  | 4 => 58
  | 5 => 50
  | 6 => 47
  | 7 => 46
  | 8 => 45
  | 9 => 26
  | _ => 23

private theorem valuation_sum (i : Fin 11) : ∑ p ∈ known i, sourceValuation p = valuationSum i := by
  fin_cases i <;> decide

/-- Lower bounds for the 2-exponent in the eleven saturated rows. -/
def minimumTwoExponent (i : Fin 11) : ℕ :=
  match i.val with
  | 0 => 34
  | 1 => 30
  | 2 => 26
  | 3 => 50
  | 4 => 58
  | 5 => 50
  | 6 => 50
  | 7 => 46
  | 8 => 46
  | 9 => 26
  | _ => 26

/-- For each row, the factors in the known prime set already force its
listed lower bound on the exponent of 2. -/
theorem row_two_exponent_lower_bound {m e : ℕ} {P : Finset ℕ} {i : Fin 11}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p)
    (hs : saturated ⊆ P) (hi : holds P i) (hm : m % 4 = 2) :
    minimumTwoExponent i ≤ m := by
  have hsum := known_two_adic_sum_le hP E (known_subset hs hi) sourceValuation
    (fun p hp => source_valuations p (known_primes i hp))
  rw [valuation_sum] at hsum
  clear * - hm hsum
  fin_cases i <;> norm_num [minimumTwoExponent, valuationSum] at hsum ⊢ <;> omega

end Erdos1052.H2Z97SaturatedCases

namespace Erdos1052.H2Z97SaturatedCases

open scoped BigOperators
open Erdos1052.H2Z97Sources (saturated)

/-- A prime outside the known set of a saturated row is strictly greater
than this cutoff. -/
def additionalPrimeCutoff (i : Fin 11) : ℕ :=
  match i.val with
  | 0 => 644692
  | 1 => 1590581
  | 2 => 317896
  | 3 => 12727146
  | 4 => 12291058
  | 5 => 12020977
  | 6 => 2513766
  | 7 => 1094405
  | 8 => 535499
  | 9 => 264916
  | _ => 158938

private theorem checked_cutoff (i : Fin 11) :
    (2 : ℚ) ≤ (1 + 1 / (additionalPrimeCutoff i : ℚ)) *
      ∏ p ∈ known i, (1 + 1 / (p : ℚ)) := by
  fin_cases i
  · change (2 : ℚ) ≤ (1 + 1 / (additionalPrimeCutoff (0 : Fin 11) : ℚ)) *
      ∏ p ∈ known (0 : Fin 11), (1 + 1 / (p : ℚ))
    have hk : known (0 : Fin 11) = ({3, 5, 7, 13, 103, 193, 1543, 49663, 210943} : Finset ℕ) := by decide
    rw [hk]
    norm_num [additionalPrimeCutoff, Finset.prod_insert, Finset.prod_singleton]
  · change (2 : ℚ) ≤ (1 + 1 / (additionalPrimeCutoff (1 : Fin 11) : ℚ)) *
      ∏ p ∈ known (1 : Fin 11), (1 + 1 / (p : ℚ))
    have hk : known (1 : Fin 11) = ({3, 5, 7, 13, 103, 193, 1543, 49663, 317857, 397303} : Finset ℕ) := by decide
    rw [hk]
    norm_num [additionalPrimeCutoff, Finset.prod_insert, Finset.prod_singleton]
  · change (2 : ℚ) ≤ (1 + 1 / (additionalPrimeCutoff (2 : Fin 11) : ℚ)) *
      ∏ p ∈ known (2 : Fin 11), (1 + 1 / (p : ℚ))
    have hk : known (2 : Fin 11) = ({3, 5, 7, 13, 103, 193, 1543, 49663, 317857} : Finset ℕ) := by decide
    rw [hk]
    norm_num [additionalPrimeCutoff, Finset.prod_insert, Finset.prod_singleton]
  · change (2 : ℚ) ≤ (1 + 1 / (additionalPrimeCutoff (3 : Fin 11) : ℚ)) *
      ∏ p ∈ known (3 : Fin 11), (1 + 1 / (p : ℚ))
    have hk : known (3 : Fin 11) = ({3, 5, 7, 13, 103, 193, 1543, 49663, 397303, 524287, 1048573, 1197367} : Finset ℕ) := by decide
    rw [hk]
    norm_num [additionalPrimeCutoff, Finset.prod_insert, Finset.prod_singleton]
  · change (2 : ℚ) ≤ (1 + 1 / (additionalPrimeCutoff (4 : Fin 11) : ℚ)) *
      ∏ p ∈ known (4 : Fin 11), (1 + 1 / (p : ℚ))
    have hk : known (4 : Fin 11) = ({3, 5, 7, 13, 103, 193, 1543, 49663, 397303, 524287, 1048573, 1938253, 3160063} : Finset ℕ) := by decide
    rw [hk]
    norm_num [additionalPrimeCutoff, Finset.prod_insert, Finset.prod_singleton]
  · change (2 : ℚ) ≤ (1 + 1 / (additionalPrimeCutoff (5 : Fin 11) : ℚ)) *
      ∏ p ∈ known (5 : Fin 11), (1 + 1 / (p : ℚ))
    have hk : known (5 : Fin 11) = ({3, 5, 7, 13, 103, 193, 1543, 49663, 397303, 524287, 1048573, 1938253, 3178423} : Finset ℕ) := by decide
    rw [hk]
    norm_num [additionalPrimeCutoff, Finset.prod_insert, Finset.prod_singleton]
  · change (2 : ℚ) ≤ (1 + 1 / (additionalPrimeCutoff (6 : Fin 11) : ℚ)) *
      ∏ p ∈ known (6 : Fin 11), (1 + 1 / (p : ℚ))
    have hk : known (6 : Fin 11) = ({3, 5, 7, 13, 103, 193, 1543, 49663, 397303, 524287, 1048573, 1938253} : Finset ℕ) := by decide
    rw [hk]
    norm_num [additionalPrimeCutoff, Finset.prod_insert, Finset.prod_singleton]
  · change (2 : ℚ) ≤ (1 + 1 / (additionalPrimeCutoff (7 : Fin 11) : ℚ)) *
      ∏ p ∈ known (7 : Fin 11), (1 + 1 / (p : ℚ))
    have hk : known (7 : Fin 11) = ({3, 5, 7, 13, 103, 193, 1543, 49663, 397303, 524287, 1048573} : Finset ℕ) := by decide
    rw [hk]
    norm_num [additionalPrimeCutoff, Finset.prod_insert, Finset.prod_singleton]
  · change (2 : ℚ) ≤ (1 + 1 / (additionalPrimeCutoff (8 : Fin 11) : ℚ)) *
      ∏ p ∈ known (8 : Fin 11), (1 + 1 / (p : ℚ))
    have hk : known (8 : Fin 11) = ({3, 5, 7, 13, 103, 193, 1543, 49663, 397303, 524287} : Finset ℕ) := by decide
    rw [hk]
    norm_num [additionalPrimeCutoff, Finset.prod_insert, Finset.prod_singleton]
  · change (2 : ℚ) ≤ (1 + 1 / (additionalPrimeCutoff (9 : Fin 11) : ℚ)) *
      ∏ p ∈ known (9 : Fin 11), (1 + 1 / (p : ℚ))
    have hk : known (9 : Fin 11) = ({3, 5, 7, 13, 103, 193, 1543, 49663, 397303} : Finset ℕ) := by decide
    rw [hk]
    norm_num [additionalPrimeCutoff, Finset.prod_insert, Finset.prod_singleton]
  · change (2 : ℚ) ≤ (1 + 1 / (additionalPrimeCutoff (10 : Fin 11) : ℚ)) *
      ∏ p ∈ known (10 : Fin 11), (1 + 1 / (p : ℚ))
    have hk : known (10 : Fin 11) = ({3, 5, 7, 13, 103, 193, 1543, 49663} : Finset ℕ) := by decide
    rw [hk]
    norm_num [additionalPrimeCutoff, Finset.prod_insert, Finset.prod_singleton]

/-- The known primes in every row give an exact cutoff for further
simple primes by the lower abundance product. -/
theorem additional_prime_gt_cutoff {m e p : ℕ} {P : Finset ℕ} {i : Fin 11}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 97 ^ e * ∏ q ∈ P, q)
    (hs : saturated ⊆ P) (hi : holds P i) (hp : p ∈ P) (hn : p ∉ known i) :
    additionalPrimeCutoff i < p :=
  OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num : Nat.Prime 97) E
    (known_subset hs hi) (checked_cutoff i) p hp hn

end Erdos1052.H2Z97SaturatedCases
