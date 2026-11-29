import Erdos1052H2Z53With6781
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052.Proth283

private def squarePower (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, d =>
    let x := squarePower m a fuel (d / 2)
    (x * x * (if d % 2 = 1 then a else 1)) % m

private theorem squarePower_modEq (m a fuel d : ℕ) (hd : d < 2 ^ fuel) :
    squarePower m a fuel d ≡ a ^ d [MOD m] := by
  induction fuel generalizing d with
  | zero =>
      have hd0 : d = 0 := by simpa using hd
      subst d
      simpa only [squarePower, pow_zero] using Nat.mod_modEq 1 m
  | succ fuel ih =>
      have hdiv : d / 2 < 2 ^ fuel := by
        rw [pow_succ] at hd
        omega
      have hodd : (if d % 2 = 1 then a else 1) = a ^ (d % 2) := by
        by_cases h : d % 2 = 1
        · simp [h]
        · have h0 : d % 2 = 0 := by omega
          simp [h0]
      have hdEq : d / 2 + d / 2 + d % 2 = d := by omega
      have hpow := ih (d / 2) hdiv
      have h := (hpow.mul hpow).mul (Nat.ModEq.refl (if d % 2 = 1 then a else 1))
      exact (Nat.mod_modEq _ m).trans (by
        simpa only [hodd, ← pow_add, hdEq] using h)

private theorem prime_of_proth_certificate {p k n a : ℕ}
    (hp : 2 ≤ p) (hpodd : ¬ 2 ∣ p) (hsq : p < (2 ^ (n + 1)) ^ 2)
    (hcert : a ^ (k * 2 ^ n) ≡ p - 1 [MOD p]) : p.Prime := by
  by_contra hcomp
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqp : q ∣ p := Nat.minFac_dvd p
  have hq2 : q ≠ 2 := by
    intro h
    exact hpodd (h ▸ hqp)
  let hPrime : Fact q.Prime := ⟨hq⟩
  have hpzero : (p : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff p q).mpr hqp
  have hpSub : ((p - 1 : ℕ) : ZMod q) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_succ, show Nat.succ (p - 1) = p by omega]
    exact hpzero
  have ha : (a : ZMod q) ^ (k * 2 ^ n) = ((p - 1 : ℕ) : ZMod q) := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact hcert.of_dvd hqp
  let x := (a : ZMod q) ^ k
  have hhalf : x ^ 2 ^ n = -1 := by
    simpa only [x, pow_mul] using ha.trans hpSub
  have hfull : x ^ 2 ^ (n + 1) = 1 := by
    rw [pow_succ (2 : ℕ) n, pow_mul, hhalf]
    simp
  have hneg : (-1 : ZMod q) ≠ 1 := by
    intro h
    have htwo : (1 : ZMod q) + 1 = 0 :=
      (congrArg (fun y : ZMod q => y + 1) h.symm).trans (neg_add_cancel 1)
    rw [one_add_one_eq_two] at htwo
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp htwo
    exact hq2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq.ne_one)
  have hx : x ≠ 0 := by
    intro hz
    have hn : 2 ^ (n + 1) ≠ 0 := by positivity
    simp only [hz, zero_pow hn, zero_ne_one] at hfull
  obtain ⟨j, hj, horder⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (orderOf_dvd_of_pow_eq_one hfull)
  have hj' : j = n + 1 := by
    by_contra hn
    have hd : orderOf x ∣ 2 ^ n := horder ▸ Nat.pow_dvd_pow 2 (by omega)
    exact hneg (hhalf.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
  have hdiv : 2 ^ (n + 1) ∣ q - 1 := by
    rw [← hj', ← horder]
    exact ZMod.orderOf_dvd_card_sub_one hx
  have hqPos : 0 < q - 1 := by have := hq.two_le; omega
  have hqBound : 2 ^ (n + 1) ≤ q := (Nat.le_of_dvd hqPos hdiv).trans (Nat.sub_le q 1)
  exact (not_le_of_gt hsq) ((Nat.pow_le_pow_left hqBound 2).trans
    (Nat.minFac_sq_le_self (by omega) hcomp))

/-- The Proth prime providing the forbidden successor 73 for index 283. -/
def factor283 : ℕ :=
  15541351137805832567355695254588151253139260287603415802670284661840802443732044480513

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_factor283 : factor283.Prime := by
  apply prime_of_proth_certificate (a := 5) (n := 141) (k := 2 ^ 141 + 1)
  · decide
  · decide
  · decide
  have hbits : (2 ^ 141 + 1) * 2 ^ 141 < (2 : ℕ) ^ 283 := by
    rw [show 283 = 141 + 142 by decide, pow_add]
    decide
  have hc := squarePower_modEq factor283 5 283 ((2 ^ 141 + 1) * 2 ^ 141) hbits
  have hval : squarePower factor283 5 283 ((2 ^ 141 + 1) * 2 ^ 141) = factor283 - 1 := by
    decide
  rw [hval] at hc
  exact hc.symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem factor283_dvd : factor283 ∣ 4 ^ (283 : ℕ) + 1 := by
  rw [show 283 = 141 + 142 by decide, pow_add]
  decide

theorem successor73_dvd : 73 ∣ factor283 + 1 := by decide

/-- The Lucas prime providing the forbidden successor 17 for index 443. -/
def factor443 : ℕ := 773339215189

private theorem squarePower_cast (m a f d : ℕ) (hd : d < 2 ^ f) :
    (squarePower m a f d : ZMod m) = (a : ZMod m) ^ d := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
  exact squarePower_modEq m a f d hd

private theorem squarePower_ne_one {m a f d : ℕ} (hd : d < 2 ^ f)
    (hr : squarePower m a f d % m ≠ 1 % m) : (a : ZMod m) ^ d ≠ 1 := by
  intro h
  have he := (squarePower_cast m a f d hd).trans h
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at he
  exact hr he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prime_factor443 : factor443.Prime := by
  apply lucas_primality factor443 (6 : ZMod factor443)
  · have hb : factor443 - 1 < (2 : ℕ) ^ 40 := by decide
    have hv : squarePower factor443 6 40 (factor443 - 1) = 1 := by decide
    exact (squarePower_cast factor443 6 40 (factor443 - 1) hb).symm.trans
      (by rw [hv, Nat.cast_one])
  · intro q hq hqd
    have hf : factor443 - 1 = 2 ^ 2 * (3 * (443 * (9283 * 15671))) := by decide
    have hcases : q = 2 ∨ q = 3 ∨ q = 443 ∨ q = 9283 ∨ q = 15671 := by
      rw [hf] at hqd
      simp only [hq.dvd_mul] at hqd
      rcases hqd with h | h | h | h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      exact squarePower_ne_one (a := 6) (f := 40) (by decide) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem factor443_dvd : factor443 ∣ 4 ^ (443 : ℕ) + 1 := by
  rw [show 443 = 221 + 222 by decide, pow_add]
  decide

theorem successor17_dvd : 17 ∣ factor443 + 1 := by decide

end OMA.Erdos1052.Proth283

/-!
# Bounds from the forced simple primes in the Erdős 1052 branch with 43783

The primes in the forced set contribute 57 factors of 2 through their successors.
They also leave room only for additional simple primes at least 107647.
-/

namespace OMA.Erdos1052Z53With421.Saturated43783

open scoped BigOperators
open Branch6781 (mem_13567_of_mem_6781 mem_131071_of_mem_43783 mem_216991_of_mem_43783)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- The forced simple primes when 3391, 6781 and 43783 occur. -/
def core : Finset ℕ := {3, 5, 7, 13, 127, 211, 421, 3391, 6781, 13567, 43783, 131071, 216991}

/-- Every prime of the saturated core occurs in the 43783 branch. -/
theorem core_subset {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) : core ⊆ P := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := F1 13 (by norm_num) (by decide) (by decide) 43783 h43783 (by decide)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h211 := F1 211 (by norm_num) (by decide) (by decide) 421 h421 (by decide)
  have h13567 := mem_13567_of_mem_6781 hP hzP E hm4 hm he h127 h421 h3391 h6781
  have h131071 := mem_131071_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783
  have h216991 := mem_216991_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783
  intro p hp
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Once the core is present, every additional simple prime is at least 107647. -/
theorem additional_prime_bound {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hS : core ⊆ P) : ∀ p ∈ P, p ∉ core → 107647 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (107646 : ℚ)) * ∏ p ∈ core, (1 + 1 / (p : ℚ)) := by
    norm_num [core, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hS hcut p hp hn)

/-- If both 430783 and 524287 are present, the remaining simple primes are at least 197592. -/
theorem additional_prime_bound_with_430783_and_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hS : core ⊆ P) (h430783 : 430783 ∈ P) (h524287 : 524287 ∈ P) :
    ∀ p ∈ P, p ∉ insert 430783 (insert 524287 core) → 197592 ≤ p := by
  have hU := Finset.insert_subset h430783 (Finset.insert_subset h524287 hS)
  have hcut : (2 : ℚ) ≤ (1 + 1 / (197591 : ℚ)) *
      ∏ p ∈ insert 430783 (insert 524287 core), (1 + 1 / (p : ℚ)) := by
    norm_num [core, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hU hcut p hp hn)

/-- The known simple successors contribute 57 factors of two. -/
theorem exponent_ge_58 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : core ⊆ P) : 58 ≤ m := by
  have hdivS : 2 ^ 57 ∣ ∏ p ∈ core, (p + 1) := by
    norm_num [core, Finset.prod_insert, Finset.prod_singleton]
  have hdivP := hdivS.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
  have h53even : 2 ∣ 1 + 53 ^ e := by
    have h53odd : Odd (53 ^ e) := (show Odd (53 : ℕ) by decide).pow
    obtain ⟨k, hk⟩ := h53odd
    exact ⟨k + 1, by omega⟩
  have hdiv : 2 ^ (57 + 1) ∣ 2 ^ (m + 1) * (53 ^ e * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← E, mul_assoc, pow_succ, mul_comm (2 ^ 57) 2]
    exact (mul_dvd_mul h53even hdivP).mul_left _
  have hno_two : ¬ 2 ∣ 53 ^ e * ∏ p ∈ P, p := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 2 ∣ (53 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow h)
    · obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
      exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hdp).symm
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hno_two).pow_left (57 + 1)
  have hpower : 2 ^ (57 + 1) ∣ 2 ^ (m + 1) := hcop.dvd_of_dvd_mul_right hdiv
  have h := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hpower
  omega

/-- For the original integer n, the saturated branch forces an exponent of at least 58. -/
theorem large_h2_exponent_ge_58_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 58 ≤ padicValNat 2 n := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 53)
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2,
      Nat.mem_primeFactors.mpr ⟨hp, hpd, h.2.ne'⟩⟩,
      Finset.notMem_singleton.mpr hp53⟩
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (divisors_of_large_h2 h hS he h4 ha).1
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he4 : 4 ≤ n.factorization 53 := by clear * - he he2; omega
  have ha22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h43783 := mem_of_dvd 43783 (by norm_num) (by decide) (by decide) hd43783
  exact exponent_ge_58 hP E h4 (core_subset hP hzP E h4 ha22 he4 h127 h421 h3391 h6781 h43783)


open Branch6781 (mem_433981_of_mem_43783 mem_524287_of_mem_43783
  mem_430783_of_mem_43783 mem_1048573_of_mem_43783)

/-- The saturated core after adjoining the divisors 433981 and 524287. -/
def extendedCore : Finset ℕ := insert 433981 (insert 524287 core)

/-- The product balance forces the extended core. -/
theorem extended_core_subset {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) : extendedCore ⊆ P :=
  Finset.insert_subset
    (mem_433981_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783)
    (Finset.insert_subset
      (mem_524287_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783)
      (core_subset hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783))

/-- Any other simple prime is at least 196926. -/
theorem additional_prime_bound_extended {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hS : extendedCore ⊆ P) : ∀ p ∈ P, p ∉ extendedCore → 196926 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (196925 : ℚ)) *
      ∏ p ∈ extendedCore, (1 + 1 / (p : ℚ)) := by
    norm_num [extendedCore, core, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hS hcut p hp hn)

/-- With 430783 present, the remaining simple primes are at least 362754. -/
theorem additional_prime_bound_extended_with_430783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hS : extendedCore ⊆ P) (h430783 : 430783 ∈ P) :
    ∀ p ∈ P, p ∉ insert 430783 extendedCore → 362754 ≤ p := by
  have hU := Finset.insert_subset h430783 hS
  have hcut : (2 : ℚ) ≤ (1 + 1 / (362753 : ℚ)) *
      ∏ p ∈ insert 430783 extendedCore, (1 + 1 / (p : ℚ)) := by
    norm_num [extendedCore, core, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hU hcut p hp hn)

/-- The known forced primes after including 430783 and 1048573. -/
def coreWith1048573 : Finset ℕ := insert 1048573 (insert 430783 extendedCore)

/-- The full known set is forced in this branch when the repeated exponent is at least 32. -/
theorem core_with_1048573_subset {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) : coreWith1048573 ⊆ P :=
  Finset.insert_subset
    (mem_1048573_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783)
    (Finset.insert_subset
      (mem_430783_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783)
      (extended_core_subset hP hzP E hm4 hm (le_trans (by decide) he) h127 h421 h3391 h6781 h43783))

/-- Every simple prime outside the known forced set is at least 554627. -/
theorem additional_prime_bound_with_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hS : coreWith1048573 ⊆ P) : ∀ p ∈ P, p ∉ coreWith1048573 → 554627 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (554626 : ℚ)) *
      ∏ p ∈ coreWith1048573, (1 + 1 / (p : ℚ)) := by
    norm_num [coreWith1048573, extendedCore, core, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hS hcut p hp hn)

/-- The extended core contributes 77 factors of two through its successors. -/
theorem exponent_ge_78 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : extendedCore ⊆ P) : 78 ≤ m := by
  have hdivS : 2 ^ 77 ∣ ∏ p ∈ extendedCore, (p + 1) := by
    norm_num [extendedCore, core, Finset.prod_insert, Finset.prod_singleton]
  have hdivP := hdivS.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
  have h53even : 2 ∣ 1 + 53 ^ e := by
    have h53odd : Odd (53 ^ e) := (show Odd (53 : ℕ) by decide).pow
    obtain ⟨k, hk⟩ := h53odd
    exact ⟨k + 1, by omega⟩
  have hdiv : 2 ^ (77 + 1) ∣ 2 ^ (m + 1) * (53 ^ e * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← E, mul_assoc, pow_succ, mul_comm (2 ^ 77) 2]
    exact (mul_dvd_mul h53even hdivP).mul_left _
  have hno_two : ¬ 2 ∣ 53 ^ e * ∏ p ∈ P, p := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 2 ∣ (53 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow h)
    · obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
      exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hdp).symm
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hno_two).pow_left (77 + 1)
  have hpower : 2 ^ (77 + 1) ∣ 2 ^ (m + 1) := hcop.dvd_of_dvd_mul_right hdiv
  have h := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hpower
  omega

private theorem pow_add_one_dvd_of_dvd_half {m d : ℕ} (hm : m % 4 = 2)
    (hd : d ∣ m / 2) : 4 ^ d + 1 ∣ 2 ^ m + 1 := by
  obtain ⟨k, hk⟩ := hd
  have ho : Odd (d * k) := Nat.odd_iff.mpr (by omega)
  have h := Odd.nat_add_dvd_pow_add_pow (4 ^ d) 1 (Nat.Odd.of_mul_right ho)
  rw [one_pow] at h
  have hmk : m = 2 * (d * k) := by omega
  rw [hmk, pow_mul, pow_mul]
  exact h

/-- Eleven prime indices are incompatible with the extended core. -/
theorem excluded_indices_extended {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : extendedCore ⊆ P) :
    ∀ d ∈ ({5,7,41,43,47,53,59,61,67,71,73} : Finset ℕ), ¬ d ∣ m / 2 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  have hcut := additional_prime_bound_extended hP E hS
  have forbid (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ))
      (hd : p ∣ 4 ^ d + 1) (hout : p ∉ extendedCore) (hlt : p < 196926) :
      ¬ d ∣ m / 2 := fun h =>
    (not_lt_of_ge (hcut p (F2 p hp hp2 hp53 (hd.trans (pow_add_one_dvd_of_dvd_half hm4 h))) hout)) hlt
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid 5 41 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 7 29 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 41 10169 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 43 173 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 47 3761 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hd
    have hp := F2 15358129 (by norm_num) (by decide) (by decide)
      ((by decide : 15358129 ∣ 4 ^ 53 + 1).trans (pow_add_one_dvd_of_dvd_half hm4 hd))
    have hq := F1 1535813 (by norm_num) (by decide) (by decide) 15358129 hp (by decide)
    have hr := F1 17 (by norm_num) (by decide) (by decide) 1535813 hq (by decide)
    exact (by decide : ¬ 196926 ≤ (17 : ℕ)) (hcut 17 hr (by decide))
  · exact forbid 59 1181 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 61 733 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 67 269 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 71 569 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 73 293 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The forced successors and forbidden indices imply m ≥ 158. -/
theorem exponent_ge_158 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : extendedCore ⊆ P) (h43783 : 43783 ∈ P) : 158 ≤ m := by
  have h78 := exponent_ge_78 hP E hm4 hS
  have h3 := OMA.Erdos1052Z53With421.BranchAbundanceLower.three_not_dvd_half_of_supplier_13
    hP E hm4 h43783 (by decide)
  have hI := excluded_indices_extended hP E hm4 hS
  by_contra! hsmall
  have hvalues : m / 2 ∈ ({39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69,71,73,75,77} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hno (d k : ℕ) (hd : d ∈ ({5,7,41,43,47,53,59,61,67,71,73} : Finset ℕ))
      (hdk : d ∣ k) (hk : m / 2 = k) : False :=
    hI d hd (hk ▸ hdk)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvalues
  rcases hvalues with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · exact h3 (hk ▸ (by decide : 3 ∣ (39 : ℕ)))
  · exact hno 41 41 (by decide) (by decide) hk
  · exact hno 43 43 (by decide) (by decide) hk
  · exact h3 (hk ▸ (by decide : 3 ∣ (45 : ℕ)))
  · exact hno 47 47 (by decide) (by decide) hk
  · exact hno 7 49 (by decide) (by decide) hk
  · exact h3 (hk ▸ (by decide : 3 ∣ (51 : ℕ)))
  · exact hno 53 53 (by decide) (by decide) hk
  · exact hno 5 55 (by decide) (by decide) hk
  · exact h3 (hk ▸ (by decide : 3 ∣ (57 : ℕ)))
  · exact hno 59 59 (by decide) (by decide) hk
  · exact hno 61 61 (by decide) (by decide) hk
  · exact h3 (hk ▸ (by decide : 3 ∣ (63 : ℕ)))
  · exact hno 5 65 (by decide) (by decide) hk
  · exact hno 67 67 (by decide) (by decide) hk
  · exact h3 (hk ▸ (by decide : 3 ∣ (69 : ℕ)))
  · exact hno 71 71 (by decide) (by decide) hk
  · exact hno 73 73 (by decide) (by decide) hk
  · exact h3 (hk ▸ (by decide : 3 ∣ (75 : ℕ)))
  · exact hno 7 77 (by decide) (by decide) hk

/-- Further prime indices excluded by the cutoff of the extended core. -/
theorem additional_excluded_indices {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : extendedCore ⊆ P) :
    ∀ d ∈ ({11,13,17,19,23,29,31,37,79,83,89,97,101,103,107,
      109,113,127,131,137,139,149} : Finset ℕ), ¬ d ∣ m / 2 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  have hcut := additional_prime_bound_extended hP E hS
  have root_mem (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ))
      (hdp : p ∣ 4 ^ d + 1) (hd : d ∣ m / 2) : p ∈ P :=
    F2 p hp hp2 hp53 (hdp.trans (pow_add_one_dvd_of_dvd_half hm4 hd))
  have forbid (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ))
      (hdp : p ∣ 4 ^ d + 1) (hout : p ∉ extendedCore) (hlt : p < 196926) : ¬ d ∣ m / 2 :=
    fun hd => (not_lt_of_ge (hcut p (root_mem d p hp hp2 hp53 hdp hd) hout)) hlt
  have forbid_next (d p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ))
      (hdp : p ∣ 4 ^ d + 1) (hq : q.Prime) (hq2 : q ≠ 2) (hq53 : q ∉ ({53} : Finset ℕ))
      (hdq : q ∣ p + 1) (hout : q ∉ extendedCore) (hlt : q < 196926) : ¬ d ∣ m / 2 := by
    intro hd
    have hqP := F1 q hq hq2 hq53 p (root_mem d p hp hp2 hp53 hdp hd) hdq
    exact (not_lt_of_ge (hcut q hqP hout)) hlt
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid 11 397 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 13 157 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 17 137 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 19 229 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 23 277 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid_next 29 107367629 8501 (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 31 5581 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 37 149 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 79 317 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 83 997 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 89 1069 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 97 389 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 101 809 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 103 41201 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 107 857 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 109 5669 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 113 58309 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 127 509 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid_next 131 642811237 10937 (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 137 189061 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 139 557 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 149 1789 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- In the extended branch, half the exponent has no prime factor below 151. -/
theorem prime_index_ge_151 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : extendedCore ⊆ P) (h43783 : 43783 ∈ P)
    {d : ℕ} (hd : d.Prime) (hdm : d ∣ m / 2) : 151 ≤ d := by
  by_contra! hsmall
  have cover : ∀ j : Fin 151, (j : ℕ).Prime →
      (j : ℕ) = 2 ∨ (j : ℕ) = 3 ∨
      (j : ℕ) ∈ ({5,7,41,43,47,53,59,61,67,71,73} : Finset ℕ) ∨
      (j : ℕ) ∈ ({11,13,17,19,23,29,31,37,79,83,89,97,101,103,107,
        109,113,127,131,137,139,149} : Finset ℕ) := by decide
  rcases cover ⟨d, hsmall⟩ hd with htwo | hthree | hlong | hmore
  · rw [show d = 2 from htwo] at hdm
    obtain ⟨k, hk⟩ := hdm
    omega
  · exact OMA.Erdos1052Z53With421.BranchAbundanceLower.three_not_dvd_half_of_supplier_13
      hP E hm4 h43783 (by decide) ((show d = 3 from hthree) ▸ hdm)
  · exact excluded_indices_extended hP E hm4 hS d hlong hdm
  · exact additional_excluded_indices hP E hm4 hS d hmore hdm

/-- The extended core forces an exponent of at least 302. -/
theorem exponent_ge_302 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : extendedCore ⊆ P) (h43783 : 43783 ∈ P) : 302 ≤ m := by
  have h78 := exponent_ge_78 hP E hm4 hS
  have hne1 : m / 2 ≠ 1 := by omega
  have hpos : 0 < m / 2 := by omega
  have hmin := prime_index_ge_151 hP E hm4 hS h43783
    (Nat.minFac_prime hne1) (Nat.minFac_dvd (m / 2))
  have hle := Nat.minFac_le hpos
  omega

private theorem modular_factor_forbids_index {m e d a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : extendedCore ⊆ P)
    (ha : a ∣ 4 ^ d + 1) (ha3 : a % 3 = 2)
    (ha2 : ¬ 2 ∣ a) (ha5 : ¬ 5 ∣ a) (ha53 : ¬ 53 ∣ a) : ¬ d ∣ m / 2 := by
  intro hd
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hce => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hce))
  obtain ⟨_, F2, F3, _, _, _, _, _⟩ := facts hP hK E
  have h5 : 5 ∈ P := hS (by decide)
  have hp3 : ∀ p ∈ a.primeFactorsList, p % 3 = 1 := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactorsList hp
    have hpa := Nat.dvd_of_mem_primeFactorsList hp
    have hp2 : p ≠ 2 := fun h => ha2 (h ▸ hpa)
    have hp53 : p ∉ ({53} : Finset ℕ) := fun h => ha53 (Finset.mem_singleton.mp h ▸ hpa)
    have hpP := F2 p hprime hp2 hp53 (hpa.trans (ha.trans (pow_add_one_dvd_of_dvd_half hm4 hd)))
    have hne0 : p % 3 ≠ 0 := by
      intro h
      have hmod := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans hpa)
      omega
    have hne2 : p % 3 ≠ 2 := by
      intro h
      have h3p : 3 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have hp5 := F3 3 Nat.prime_three (by decide) (by decide) p hpP 5 h5 h3p (by decide)
      exact ha5 (hp5 ▸ hpa)
    omega
  have mod_prod (L : List ℕ) (hL : ∀ p ∈ L, p % 3 = 1) : L.prod % 3 = 1 := by
    induction L with
    | nil => decide
    | cons p L ih =>
      have hp := hL p (List.mem_cons_self ..)
      have htail := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
      rw [List.prod_cons, Nat.mul_mod, hp, htail]
  have h := mod_prod a.primeFactorsList hp3
  rw [Nat.prod_primeFactorsList (by omega : a ≠ 0)] at h
  omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
set_option exponentiation.threshold 300 in
/-- Every prime index from 151 through 269 is excluded in the extended branch. -/
theorem excluded_indices_151_through_269 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : extendedCore ⊆ P) :
    ∀ d ∈ ({151,157,163,167,173,179,181,191,193,197,199,211,223,227,
      229,233,239,241,251,257,263,269} : Finset ℕ), ¬ d ∣ m / 2 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  have hcut := additional_prime_bound_extended hP E hS
  have root_mem (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ))
      (hdp : p ∣ 4 ^ d + 1) (hd : d ∣ m / 2) : p ∈ P :=
    F2 p hp hp2 hp53 (hdp.trans (pow_add_one_dvd_of_dvd_half hm4 hd))
  have forbid (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ))
      (hdp : p ∣ 4 ^ d + 1) (hout : p ∉ extendedCore) (hlt : p < 196926) : ¬ d ∣ m / 2 :=
    fun hd => (not_lt_of_ge (hcut p (root_mem d p hp hp2 hp53 hdp hd) hout)) hlt
  have forbid_next (d p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ))
      (hdp : p ∣ 4 ^ d + 1) (hq : q.Prime) (hq2 : q ≠ 2) (hq53 : q ∉ ({53} : Finset ℕ))
      (hdq : q ∣ p + 1) (hout : q ∉ extendedCore) (hlt : q < 196926) : ¬ d ∣ m / 2 := by
    intro hd
    have hqP := F1 q hq hq2 hq53 p (root_mem d p hp hp2 hp53 hdp hd) hdq
    exact (not_lt_of_ge (hcut q hqP hout)) hlt
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  -- The two factor witnesses for 151 and 239 are checked with exact arithmetic.
  -- https://factordb.com/index.php?id=1000000000012150326
  -- https://factordb.com/index.php?id=1000000000012150502
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact modular_factor_forbids_index hP E hm4 hS (a := 130530323901899210670077)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid_next 157 2790467761 1493 (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 163 653 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid_next 167 75005713 23 (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm4 hS (a := 13625405957)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm4 hS (a := 31815461)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 181 9413 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 191 3821 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 193 773 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 197 4729 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 199 797 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm4 hS (a := 95110361)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 223 11597 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 227 5449 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 229 2749 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 233 30757 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm4 hS (a := 77852679293)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm4 hS (a := 15594629)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 251 5021 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm4 hS (a := 360197837)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 263 119929 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 269 2153 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 16384 in
/-- Half the exponent has no prime factor below 271 in the extended branch. -/
theorem prime_index_ge_271 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : extendedCore ⊆ P) (h43783 : 43783 ∈ P)
    {d : ℕ} (hd : d.Prime) (hdm : d ∣ m / 2) : 271 ≤ d := by
  by_contra! hsmall
  have hlo := prime_index_ge_151 hP E hm4 hS h43783 hd hdm
  have cover : ∀ j : Fin 271, 151 ≤ (j : ℕ) → (j : ℕ).Prime →
      (j : ℕ) ∈ ({151,157,163,167,173,179,181,191,193,197,199,211,223,227,
        229,233,239,241,251,257,263,269} : Finset ℕ) := by decide
  exact excluded_indices_151_through_269 hP E hm4 hS d (cover ⟨d, hsmall⟩ hlo hd) hdm

/-- The extended branch forces an exponent of at least 542. -/
theorem exponent_ge_542 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : extendedCore ⊆ P) (h43783 : 43783 ∈ P) : 542 ≤ m := by
  have h302 := exponent_ge_302 hP E hm4 hS h43783
  have hne1 : m / 2 ≠ 1 := by omega
  have hpos : 0 < m / 2 := by omega
  have hmin := prime_index_ge_271 hP E hm4 hS h43783
    (Nat.minFac_prime hne1) (Nat.minFac_dvd (m / 2))
  have hle := Nat.minFac_le hpos
  omega

private def excludedIndices271To499 : Finset ℕ :=
  {271, 277, 281, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
   359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
   439, 449, 457, 461, 463, 467, 479, 487, 491, 499}

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
set_option exponentiation.threshold 550 in
/-- Factor witnesses exclude 36 further prime indices using the larger forced set. -/
theorem excluded_indices_with_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : coreWith1048573 ⊆ P) :
    ∀ d ∈ excludedIndices271To499, ¬ d ∣ m / 2 := by
  have hS15 : extendedCore ⊆ P := (by decide : extendedCore ⊆ coreWith1048573).trans hS
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  have hcut := additional_prime_bound_with_1048573 hP E hS
  have root_mem (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ))
      (hdp : p ∣ 4 ^ d + 1) (hd : d ∣ m / 2) : p ∈ P :=
    F2 p hp hp2 hp53 (hdp.trans (pow_add_one_dvd_of_dvd_half hm4 hd))
  have forbid (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ))
      (hdp : p ∣ 4 ^ d + 1) (hout : p ∉ coreWith1048573) (hlt : p < 554627) : ¬ d ∣ m / 2 :=
    fun hd => (not_lt_of_ge (hcut p (root_mem d p hp hp2 hp53 hdp hd) hout)) hlt
  have forbid_next (d p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ))
      (hdp : p ∣ 4 ^ d + 1) (hq : q.Prime) (hq2 : q ≠ 2) (hq53 : q ∉ ({53} : Finset ℕ))
      (hdq : q ∣ p + 1) (hout : q ∉ coreWith1048573) (hlt : q < 554627) :
      ¬ d ∣ m / 2 := by
    intro hd
    have hqP := F1 q hq hq2 hq53 p (root_mem d p hp hp2 hp53 hdp hd) hdq
    exact (not_lt_of_ge (hcut q hqP hout)) hlt
  intro d hd
  simp only [excludedIndices271To499, Finset.mem_insert, Finset.mem_singleton] at hd
  -- The congruence witnesses use exact factors recorded by FactorDB for
  -- 2 ^ 634 + 1, 2 ^ 706 + 1, 2 ^ 734 + 1, 2 ^ 842 + 1 and 2 ^ 926 + 1.
  -- Lean checks their divisibility and residues independently.
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid 271 97561 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 277 1109 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 281 3373 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 293 5861 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 307 1229 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 311 6221 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 313 42569 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm4 hS15 (a := 344759057)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm4 hS15 (a := 589181)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 337 5393 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 347 2777 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 349 8377 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm4 hS15 (a := 541028249071570661)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid_next 359 585889 41
      (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm4 hS15 (a := 92525303484856757)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 373 1493 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 379 4549 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 383 4597 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 389 17117 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 397 11117 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 401 3209 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 409 1637 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 419 53633 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm4 hS15 (a := 31142213)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 431 91373 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 433 1733 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid_next 439 695377 37
      (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact forbid 449 3593 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 457 71293 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 461 14753 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact modular_factor_forbids_index hP E hm4 hS15 (a := 16694937341)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 467 252181 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid_next 479 6380281 257
      (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact forbid 487 1949 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 491 3929 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact forbid 499 1997 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
/-- Below 503, the only prime indices left are 283 and 443. -/
theorem prime_index_eq_283_or_443_or_ge_503 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : coreWith1048573 ⊆ P) (h43783 : 43783 ∈ P)
    {d : ℕ} (hd : d.Prime) (hdm : d ∣ m / 2) :
    d = 283 ∨ d = 443 ∨ 503 ≤ d := by
  by_cases hlarge : 503 ≤ d
  · exact Or.inr (Or.inr hlarge)
  have hS15 : extendedCore ⊆ P := (by decide : extendedCore ⊆ coreWith1048573).trans hS
  have hlo := prime_index_ge_271 hP E hm4 hS15 h43783 hd hdm
  have cover : ∀ j : Fin 503, 271 ≤ (j : ℕ) → (j : ℕ).Prime →
      (j : ℕ) = 283 ∨ (j : ℕ) = 443 ∨ (j : ℕ) ∈ excludedIndices271To499 := by decide
  rcases cover ⟨d, Nat.lt_of_not_ge hlarge⟩ hlo hd with h283 | h443 | hmem
  · exact Or.inl h283
  · exact Or.inr (Or.inl h443)
  · exact (excluded_indices_with_1048573 hP E hm4 hS d hmem hdm).elim

/-- Up to 1006 there are only two possible exponents in the larger forced set. -/
theorem exponent_eq_566_or_886_or_ge_1006 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : coreWith1048573 ⊆ P) (h43783 : 43783 ∈ P) :
    m = 566 ∨ m = 886 ∨ 1006 ≤ m := by
  have hS15 : extendedCore ⊆ P := (by decide : extendedCore ⊆ coreWith1048573).trans hS
  have h542 := exponent_ge_542 hP E hm4 hS15 h43783
  by_cases hlarge : 1006 ≤ m
  · exact Or.inr (Or.inr hlarge)
  have hne1 : m / 2 ≠ 1 := by omega
  have hpos : 0 < m / 2 := by omega
  have hle := Nat.minFac_le hpos
  have hdiv := Nat.minFac_dvd (m / 2)
  rcases prime_index_eq_283_or_443_or_ge_503 hP E hm4 hS h43783 (Nat.minFac_prime hne1) hdiv with
      h283 | h443 | h503
  · rw [h283] at hdiv
    obtain ⟨k, hk⟩ := hdiv
    exact Or.inl (by omega)
  · rw [h443] at hdiv
    obtain ⟨k, hk⟩ := hdiv
    exact Or.inr (Or.inl (by omega))
  · omega

private theorem large_core_forbids_index_with_successor {m e d p q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : coreWith1048573 ⊆ P)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ∉ ({53} : Finset ℕ)) (hdp : p ∣ 4 ^ d + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq53 : q ∉ ({53} : Finset ℕ)) (hdq : q ∣ p + 1)
    (hqS : q ∉ coreWith1048573) (hqcut : q < 554627) : ¬ d ∣ m / 2 := by
  intro hd
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hce => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hce))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  have hpP := F2 p hp hp2 hp53 (hdp.trans (pow_add_one_dvd_of_dvd_half hm4 hd))
  have hqP := F1 q hq hq2 hq53 p hpP hdq
  exact (not_lt_of_ge (additional_prime_bound_with_1048573 hP E hS q hqP hqS)) hqcut

/-- The Proth-certified factor of 4^283 + 1 forces the forbidden prime 73. -/
theorem index_283_excluded {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : coreWith1048573 ⊆ P) : ¬ 283 ∣ m / 2 := by
  open OMA.Erdos1052.Proth283 in
  exact large_core_forbids_index_with_successor hP E hm4 hS prime_factor283 (by decide)
    (by decide) factor283_dvd (by norm_num) (by decide) (by decide) successor73_dvd
    (by decide) (by decide)

/-- The Lucas-certified factor of 4^443 + 1 forces the forbidden prime 17. -/
theorem index_443_excluded {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : coreWith1048573 ⊆ P) : ¬ 443 ∣ m / 2 := by
  open OMA.Erdos1052.Proth283 in
  exact large_core_forbids_index_with_successor hP E hm4 hS prime_factor443 (by decide)
    (by decide) factor443_dvd (by norm_num) (by decide) (by decide) successor17_dvd
    (by decide) (by decide)

/-- Every prime factor of half the exponent is at least 503. -/
theorem prime_index_ge_503 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : coreWith1048573 ⊆ P) (h43783 : 43783 ∈ P)
    {d : ℕ} (hd : d.Prime) (hdm : d ∣ m / 2) : 503 ≤ d := by
  rcases prime_index_eq_283_or_443_or_ge_503 hP E hm4 hS h43783 hd hdm with rfl | rfl | hlarge
  · exact (index_283_excluded hP E hm4 hS hdm).elim
  · exact (index_443_excluded hP E hm4 hS hdm).elim
  · exact hlarge

/-- The larger forced set gives an exponent of at least 1006. -/
theorem exponent_ge_1006 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hS : coreWith1048573 ⊆ P) (h43783 : 43783 ∈ P) :
    1006 ≤ m := by
  rcases exponent_eq_566_or_886_or_ge_1006 hP E hm4 hS h43783 with h566 | h886 | hlarge
  · exact (index_283_excluded hP E hm4 hS (by rw [h566])).elim
  · exact (index_443_excluded hP E hm4 hS (by rw [h886])).elim
  · exact hlarge

private theorem large_h2_balance_with_1048573 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ padicValNat 2 n + 1) * (1 + 53 ^ n.factorization 53) * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * 53 ^ n.factorization 53 * ∏ p ∈ P, p) ∧
      coreWith1048573 ⊆ P ∧ 43783 ∈ P := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 53)
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2,
      Nat.mem_primeFactors.mpr ⟨hp, hpd, h.2.ne'⟩⟩,
      Finset.notMem_singleton.mpr hp53⟩
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (divisors_of_large_h2 h hS he h4 ha).1
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 53 := by clear * - he he2; omega
  have ha22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h43783 := mem_of_dvd 43783 (by norm_num) (by decide) (by decide) hd43783
  exact ⟨P, hP, E,
    core_with_1048573_subset hP hzP E h4 ha22 he32 h127 h421 h3391 h6781 h43783, h43783⟩

/-- For the original integer n, the exponent is 566 or 886 or at least 1006. -/
theorem large_h2_exponent_cases_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) :
    padicValNat 2 n = 566 ∨ padicValNat 2 n = 886 ∨ 1006 ≤ padicValNat 2 n := by
  obtain ⟨P, hP, E, hS', h43783⟩ :=
    large_h2_balance_with_1048573 h hS he h4 ha hd3391 hd6781 hd43783
  exact exponent_eq_566_or_886_or_ge_1006 hP E h4 hS' h43783

/-- For the original integer n, the 43783 branch forces an exponent of at least 1006. -/
theorem large_h2_exponent_ge_1006_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 1006 ≤ padicValNat 2 n := by
  obtain ⟨P, hP, E, hS', h43783⟩ :=
    large_h2_balance_with_1048573 h hS he h4 ha hd3391 hd6781 hd43783
  exact exponent_ge_1006 hP E h4 hS' h43783

/-- For the original integer n, the extended branch gives the earlier bound of 542. -/
theorem large_h2_exponent_ge_542_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 542 ≤ padicValNat 2 n := by
  rcases large_h2_exponent_cases_of_43783 h hS he h4 ha hd3391 hd6781 hd43783 with h566 | h886 | h1006 <;>
    omega

/-- For the original integer n, the extended branch also gives the earlier bound of 302. -/
theorem large_h2_exponent_ge_302_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 302 ≤ padicValNat 2 n :=
  le_trans (by decide) (large_h2_exponent_ge_542_of_43783 h hS he h4 ha hd3391 hd6781 hd43783)

/-- For the original integer n, the extended branch also gives the earlier bound of 158. -/
theorem large_h2_exponent_ge_158_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 158 ≤ padicValNat 2 n :=
  le_trans (by decide) (large_h2_exponent_ge_302_of_43783 h hS he h4 ha hd3391 hd6781 hd43783)

end OMA.Erdos1052Z53With421.Saturated43783
