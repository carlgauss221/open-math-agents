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
