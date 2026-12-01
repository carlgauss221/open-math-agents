import Erdos1052Z11SingleNonseedCandidatesAt2362Base
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TerminalExclusion4018

open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 7000

/-- Square repeatedly after reducing the initial value modulo the candidate. -/
def repeatedSquareResidue (m x : ℕ) : ℕ → ℕ
  | 0 => x % m
  | k + 1 =>
    let y := repeatedSquareResidue m x k
    (y * y) % m

private theorem repeated_square_residue_modEq (m x k : ℕ) :
    repeatedSquareResidue m x k ≡ x ^ (2 ^ k) [MOD m] := by
  induction k with
  | zero => simpa only [repeatedSquareResidue, pow_zero, pow_one] using Nat.mod_modEq x m
  | succ k ih =>
    have hExp : (2 : ℕ) ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_two]
    have hSquare := (Nat.mod_modEq _ m).trans (ih.mul ih)
    simpa only [repeatedSquareResidue, ← pow_add, hExp] using hSquare

/-- Use the exponent (r+1=2^w q) and compare the residue with (a^2).
Only the short odd part needs a general modular exponentiation. -/
def terminalFermatRowGood4018 (w q a : ℕ) : Prop :=
  let r := nonseedValue2362 w q
  0 < a ∧ a < r ∧ q < 2 ^ 64 ∧
    repeatedSquareResidue r (squarePower r a 64 q) w % r ≠ a ^ 2 % r

instance (w q a : ℕ) : Decidable (terminalFermatRowGood4018 w q a) := by
  unfold terminalFermatRowGood4018
  infer_instance

theorem terminal_not_prime_of_lifted_fermat4018 {w q a : ℕ}
    (hCheck : terminalFermatRowGood4018 w q a) : ¬ (nonseedValue2362 w q).Prime := by
  let r := nonseedValue2362 w q
  obtain ⟨ha, hax, hBits, hBad⟩ := hCheck
  intro hPrime
  let hPrimeFact : Fact r.Prime := ⟨hPrime⟩
  have haNonzero : (a : ZMod r) ≠ 0 := fun hZero =>
    hax.not_ge (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a r).mp hZero))
  have hFermat := ZMod.pow_card_sub_one_eq_one haNonzero
  have hExp : q * (2 : ℕ) ^ w = (r - 1) + 2 := by
    have hrPos : 0 < r := ha.trans hax
    have hrEq : r = (2 : ℕ) ^ w * q - 1 := rfl
    rw [Nat.mul_comm q]
    omega
  have hZ : (a : ZMod r) ^ (q * 2 ^ w) = (a : ZMod r) ^ 2 := by
    rw [hExp, pow_add, hFermat, one_mul]
  have hTarget : a ^ (q * 2 ^ w) ≡ a ^ 2 [MOD r] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow] using hZ)
  have hInitial := squarePower_modEq r a 64 q hBits
  have hSquare := repeated_square_residue_modEq r (squarePower r a 64 q) w
  apply hBad
  exact ((hSquare.trans (hInitial.pow _)).trans (by simpa only [pow_mul] using hTarget))

#print axioms terminal_not_prime_of_lifted_fermat4018

end OMA.Erdos1052Z11TerminalExclusion4018
