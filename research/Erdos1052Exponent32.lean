import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic

/-! The certificate rules for the exponent class e = 32 modulo 64 in Erdős 1052.

The balance equation and uniqueness condition come from H2 of the reduction in
pull request 15903. A certificate propagates odd prime divisors through the
simple factors and finds an odd square outside the unique repeated prime.

The companion Python scan constructs and checks certificates for 229 of the 314
possible primes, with 85 remaining. The reduction already excludes the z = 7
case in this exponent class. The rules and two representative cases below
are formally checked in Lean.
-/

namespace Erdos1052Exponent32

open scoped BigOperators

structure Balance (n a z e : ℕ) (P : Finset ℕ) : Prop where
  exponent : e % 64 = 32
  equation : (2 ^ a + 1) * (z ^ e + 1) * ∏ q ∈ P, (q + 1) = 2 * n
  simple : ∀ p, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → p ∈ P
  unique : ∀ p, p.Prime → p ≠ 2 → p ≠ z → ¬ p ^ 2 ∣ n

private theorem root_factor_dvd {z e : ℕ} (he : e % 64 = 32) : z ^ 32 + 1 ∣ z ^ e + 1 := by
  let j := 2 * (e / 64) + 1
  have hj : Odd j := ⟨e / 64, rfl⟩
  have he' : e = 32 * j := by
    dsimp [j]
    omega
  have hd := hj.nat_add_dvd_pow_add_pow (z ^ 32) 1
  rwa [one_pow, ← pow_mul, ← he'] at hd

private theorem cancel_two {p k n : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hd : p ^ k ∣ 2 * n) : p ^ k ∣ n := by
  have hnd : ¬ p ∣ 2 := by
    intro h
    exact h2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le)
  have hc : p.Coprime 2 := (hp.coprime_iff_not_dvd).mpr hnd
  exact (hc.pow_left k).dvd_of_dvd_mul_left hd

private theorem dvd_prod_of_dvd_term {d q : ℕ} {P : Finset ℕ}
    (hq : q ∈ P) (hd : d ∣ q + 1) : d ∣ ∏ x ∈ P, (x + 1) := by
  rw [← Finset.mul_prod_erase P (fun x => x + 1) hq]
  exact dvd_mul_of_dvd_left hd _

theorem mem_of_root {n a z e p : ℕ} {P : Finset ℕ} (h : Balance n a z e P)
    (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z) (hd : p ∣ z ^ 32 + 1) : p ∈ P := by
  have hd' := hd.trans (root_factor_dvd h.exponent)
  have hleft : p ∣ (2 ^ a + 1) * (z ^ e + 1) * ∏ q ∈ P, (q + 1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd' _) _
  rw [h.equation] at hleft
  have hn : p ^ 1 ∣ 2 * n := by simpa using hleft
  exact h.simple p hp h2 hz (by simpa using cancel_two hp h2 hn)

theorem mem_of_successor {n a z e p q : ℕ} {P : Finset ℕ}
    (h : Balance n a z e P) (hq : q ∈ P) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z)
    (hd : p ∣ q + 1) : p ∈ P := by
  have hleft : p ∣ (2 ^ a + 1) * (z ^ e + 1) * ∏ x ∈ P, (x + 1) :=
    dvd_mul_of_dvd_right (dvd_prod_of_dvd_term hq hd) _
  rw [h.equation] at hleft
  have hn : p ^ 1 ∣ 2 * n := by simpa using hleft
  exact h.simple p hp h2 hz (by simpa using cancel_two hp h2 hn)

private theorem contradiction_of_square {n a z e p : ℕ} {P : Finset ℕ}
    (h : Balance n a z e P) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z)
    (hd : p ^ 2 ∣ (2 ^ a + 1) * (z ^ e + 1) * ∏ q ∈ P, (q + 1)) : False := by
  rw [h.equation] at hd
  exact h.unique p hp h2 hz (cancel_two hp h2 hd)

theorem root_square {n a z e p : ℕ} {P : Finset ℕ}
    (h : Balance n a z e P) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z)
    (hsq : p ^ 2 ∣ z ^ 32 + 1) : False :=
  contradiction_of_square h hp h2 hz
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hsq.trans (root_factor_dvd h.exponent)) _) _)

theorem successor_square {n a z e p q : ℕ} {P : Finset ℕ}
    (h : Balance n a z e P) (hq : q ∈ P) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z)
    (hsq : p ^ 2 ∣ q + 1) : False :=
  contradiction_of_square h hp h2 hz (dvd_mul_of_dvd_right (dvd_prod_of_dvd_term hq hsq) _)

theorem root_and_successor {n a z e p q : ℕ} {P : Finset ℕ}
    (h : Balance n a z e P) (hq : q ∈ P) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z)
    (hr : p ∣ z ^ 32 + 1) (hs : p ∣ q + 1) : False := by
  have hx : p ∣ (2 ^ a + 1) * (z ^ e + 1) :=
    dvd_mul_of_dvd_right (hr.trans (root_factor_dvd h.exponent)) _
  have hy := dvd_prod_of_dvd_term hq hs
  apply contradiction_of_square h hp h2 hz
  simpa only [pow_two] using mul_dvd_mul hx hy

theorem two_successors {n a z e p q r : ℕ} {P : Finset ℕ}
    (h : Balance n a z e P) (hq : q ∈ P) (hr : r ∈ P) (hqr : q ≠ r)
    (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ z) (hdq : p ∣ q + 1) (hdr : p ∣ r + 1) : False := by
  have hremain : r ∈ P.erase q := Finset.mem_erase.mpr ⟨hqr.symm, hr⟩
  have hsq : p ^ 2 ∣ ∏ x ∈ P, (x + 1) := by
    rw [← Finset.mul_prod_erase P (fun x => x + 1) hq, pow_two]
    exact mul_dvd_mul hdq (dvd_prod_of_dvd_term hremain hdr)
  exact contradiction_of_square h hp h2 hz (dvd_mul_of_dvd_right hsq _)

set_option maxRecDepth 8192 in
theorem excludes_23 {n a e : ℕ} {P : Finset ℕ} (h : Balance n a 23 e P) : False := by
  have h257 := mem_of_root h (p := 257) (by decide) (by decide) (by decide) (by decide)
  have h43 := mem_of_successor h h257 (p := 43) (by decide) (by decide) (by decide) (by decide)
  have h11 := mem_of_successor h h43 (p := 11) (by decide) (by decide) (by decide) (by decide)
  exact two_successors h h257 h11 (p := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem excludes_137 {n a e : ℕ} {P : Finset ℕ} (h : Balance n a 137 e P) : False := by
  have hq := mem_of_root h (p := 1601) (by decide) (by decide) (by decide) (by decide)
  exact successor_square h hq (p := 3) (by decide) (by decide) (by decide) (by decide)

end Erdos1052Exponent32
