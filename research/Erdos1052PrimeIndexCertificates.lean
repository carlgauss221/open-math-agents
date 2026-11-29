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


private theorem prime_of_lucas_list {p a fuel : ℕ} (hbits : p - 1 < 2 ^ fuel)
    (factors : List ℕ) (hprod : factors.prod = p - 1)
    (hprime : ∀ q ∈ factors, q.Prime)
    (hone : squarePower p a fuel (p - 1) = 1)
    (hnontrivial : factors.all (fun q =>
      squarePower p a fuel ((p - 1) / q) % p != 1 % p) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · exact (squarePower_cast p a fuel (p - 1) hbits).symm.trans
      (by rw [hone, Nat.cast_one])
  · intro q hq hd
    have mem_of_dvd :
        ∀ fs : List ℕ, (∀ r ∈ fs, r.Prime) → q ∣ fs.prod → q ∈ fs := by
      intro fs
      induction fs with
      | nil =>
        intro _ h
        exact (hq.not_dvd_one (by simpa using h)).elim
      | cons r fs ih =>
        intro hfs h
        rw [List.prod_cons, hq.dvd_mul] at h
        rcases h with hr | htail
        · exact List.mem_cons.mpr <| Or.inl <|
            (Nat.prime_dvd_prime_iff_eq hq (hfs r (List.mem_cons_self))).mp hr
        · exact List.mem_cons.mpr <| Or.inr <|
            ih (fun s hs => hfs s (List.mem_cons_of_mem r hs)) htail
    have hqmem := mem_of_dvd factors hprime (hprod ▸ hd)
    have hnot := List.all_eq_true.mp hnontrivial q hqmem
    exact squarePower_ne_one
      (lt_of_le_of_lt (Nat.div_le_self _ _) hbits) (by simpa using hnot)

set_option maxRecDepth 4096 in
private theorem prime_aux_for_1723 : (16271191 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide)
    [2, 3, 3, 5, 13, 13907] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The Lucas prime providing the forbidden successor 19 for index 1723. -/
def factor1723 : ℕ := 2099331561841897633

set_option maxRecDepth 4096 in
theorem prime_factor1723 : factor1723.Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 61) (by decide)
    [2, 2, 2, 2, 2, 3, 103, 1723, 7573, 16271191] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_aux_for_1723 | norm_num

theorem factor1723_dvd : factor1723 ∣ 4 ^ (1723 : ℕ) + 1 := by
  have hmod := squarePower_modEq factor1723 4 11 1723 (by decide)
  change _ % factor1723 = _ % factor1723 at hmod
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, ← hmod]
  decide

theorem successor19_dvd : 19 ∣ factor1723 + 1 := by decide


set_option maxRecDepth 4096 in
private theorem prime_28136152951 : (28136152951 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 35) (by decide)
    [2, 3, 5, 5, 89, 409, 5153] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
private theorem prime_6415042872829 : (6415042872829 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 43) (by decide)
    [2, 2, 3, 19, 28136152951] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_28136152951 | norm_num

/-- The Lucas prime providing the forbidden successor 29 for index 1979. -/
def factor1979 : ℕ := 252587078442657646537

set_option maxRecDepth 4096 in
theorem prime_factor1979 : factor1979.Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 68) (by decide)
    [2, 2, 2, 3, 829, 1979, 6415042872829] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_6415042872829 | norm_num

theorem factor1979_dvd : factor1979 ∣ 4 ^ (1979 : ℕ) + 1 := by
  have hmod := squarePower_modEq factor1979 4 11 1979 (by decide)
  change _ % factor1979 = _ % factor1979 at hmod
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, ← hmod]
  decide

theorem successor29_dvd : 29 ∣ factor1979 + 1 := by decide


set_option maxRecDepth 4096 in
private theorem prime_503351 : (503351 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide)
    [2, 5, 5, 10067] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
private theorem prime_1121268487 : (1121268487 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 31) (by decide)
    [2, 3, 13, 503, 28579] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The Lucas prime providing the forbidden successor 2393 for index 2267. -/
def factor2267 : ℕ := 434417855820434767471513

set_option maxRecDepth 4096 in
theorem prime_factor2267 : factor2267.Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 79) (by decide)
    [2, 2, 2, 3, 7, 43, 47, 2267, 503351, 1121268487] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_503351 | exact prime_1121268487 | norm_num

theorem factor2267_dvd : factor2267 ∣ 4 ^ (2267 : ℕ) + 1 := by
  have hmod := squarePower_modEq factor2267 4 12 2267 (by decide)
  change _ % factor2267 = _ % factor2267 at hmod
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, ← hmod]
  decide

theorem successor2393_dvd : 2393 ∣ factor2267 + 1 := by decide

/-- A prime factor of the index 3361 power with a forbidden successor factor. -/
def factor3361 : ℕ := 148784749

set_option maxRecDepth 4096 in
theorem prime_factor3361 : factor3361.Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 28) (by decide)
    [2, 2, 3, 7, 17, 31, 3361] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem factor3361_dvd : factor3361 ∣ 4 ^ (3361 : ℕ) + 1 := by
  have hmod := squarePower_modEq factor3361 4 12 3361 (by decide)
  change _ % factor3361 = _ % factor3361 at hmod
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, ← hmod]
  decide

theorem successor595139_dvd : 595139 ∣ factor3361 + 1 := by decide

/-- A prime factor used in the certificate for index 3089. -/
def factor3089 : ℕ := 17273689

set_option maxRecDepth 4096 in
theorem prime_factor3089 : factor3089.Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 25) (by decide)
    [2, 2, 2, 3, 233, 3089] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem factor3089_dvd : factor3089 ∣ 4 ^ (3089 : ℕ) + 1 := by
  have hmod := squarePower_modEq factor3089 4 12 3089 (by decide)
  change _ % factor3089 = _ % factor3089 at hmod
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, ← hmod]
  decide

/-- A prime factor used in the certificate for index 3947. -/
def factor3947 : ℕ := 170368309

set_option maxRecDepth 4096 in
theorem prime_factor3947 : factor3947.Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 28) (by decide)
    [2, 2, 3, 3, 11, 109, 3947] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem factor3947_dvd : factor3947 ∣ 4 ^ (3947 : ℕ) + 1 := by
  have hmod := squarePower_modEq factor3947 4 12 3947 (by decide)
  change _ % factor3947 = _ % factor3947 at hmod
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, ← hmod]
  decide

/- Prime witnesses used by the index sieve from 4096 to 6144. -/
set_option maxRecDepth 4096 in
private theorem prime_witness_631357 : (631357 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 2, 3, 11, 4783] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
private theorem prime_witness_10631 : (10631 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 14) (by decide)
    [2, 5, 1063] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
private theorem prime_witness_3635803 : (3635803 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide)
    [2, 3, 3, 19, 10631] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_10631 | norm_num

set_option maxRecDepth 4096 in
theorem prime_witness_686388140561423737 : (686388140561423737 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 60) (by decide)
    [2, 2, 2, 3, 3, 4153, 631357, 3635803] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_631357 | exact prime_witness_3635803 | norm_num

set_option maxRecDepth 4096 in
theorem prime_witness_34074497 : (34074497 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 509, 523] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
theorem prime_witness_11780101 : (11780101 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 24) (by decide)
    [2, 2, 3, 3, 3, 5, 5, 4363] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
theorem prime_witness_5890051 : (5890051 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide)
    [2, 3, 3, 3, 5, 5, 4363] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
theorem prime_witness_17438233 : (17438233 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 25) (by decide)
    [2, 2, 2, 3, 7, 23, 4513] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
theorem prime_witness_6638773 : (6638773 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 23) (by decide)
    [2, 2, 3, 7, 17, 4649] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
theorem prime_witness_19991989 : (19991989 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 25) (by decide)
    [2, 2, 3, 3, 3, 37, 5003] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
theorem prime_witness_4176217 : (4176217 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 22) (by decide)
    [2, 2, 2, 3, 3, 11, 5273] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
theorem prime_witness_2088109 : (2088109 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 2, 3, 3, 11, 5273] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
theorem prime_witness_12144313 : (12144313 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide)
    [2, 2, 2, 3, 3, 31, 5441] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
theorem prime_witness_12752653 : (12752653 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide)
    [2, 2, 3, 11, 17, 5683] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
theorem prime_witness_7163017 : (7163017 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide)
    [2, 2, 2, 3, 7, 7, 6091] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.Erdos1052.Proth283
