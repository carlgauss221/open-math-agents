import Erdos1052Z11PowTwoModKernel
import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11PowTwoMod

theorem pow_two_mod_modEq (q k r : ℕ) :
    powTwoMod q k r ≡ r ^ (2 ^ k) [MOD q] := by
  induction k generalizing r with
  | zero => simp [powTwoMod, Nat.ModEq]
  | succ k ih =>
    calc
      powTwoMod q (k + 1) r ≡ ((r * r) % q) ^ (2 ^ k) [MOD q] := by
        rw [pow_two_mod_succ]
        exact ih _
      _ ≡ (r * r) ^ (2 ^ k) [MOD q] := (Nat.mod_modEq (r * r) q).pow _
      _ = r ^ (2 ^ (k + 1)) := by
        rw [← pow_two, ← pow_mul, pow_succ (2 : ℕ), Nat.mul_comm (2 : ℕ) (2 ^ k)]

theorem pow_two_mod_extend {q k r u : ℕ} (hCheckpoint : u ≡ r ^ (2 ^ k) [MOD q]) (l : ℕ) :
    powTwoMod q l u ≡ r ^ (2 ^ (k + l)) [MOD q] := by
  calc
    powTwoMod q l u ≡ u ^ (2 ^ l) [MOD q] := pow_two_mod_modEq q l u
    _ ≡ (r ^ (2 ^ k)) ^ (2 ^ l) [MOD q] := hCheckpoint.pow _
    _ = r ^ (2 ^ (k + l)) := by rw [← pow_mul, pow_add]

theorem pow_two_mod_lt {q k r : ℕ} (hr : r < q) : powTwoMod q k r < q := by
  induction k generalizing r with
  | zero => exact hr
  | succ k ih =>
    rw [pow_two_mod_succ]
    exact ih (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le r) hr))

theorem pow_two_mod_eq_mod {q k r : ℕ} (hr : r < q) :
    powTwoMod q k r = r ^ (2 ^ k) % q := by
  have h := pow_two_mod_modEq q k r
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt (pow_two_mod_lt (k := k) hr)] at h

#print axioms pow_two_mod_succ
#print axioms pow_two_mod_add
#print axioms pow_two_mod_modEq
#print axioms pow_two_mod_extend
#print axioms pow_two_mod_eq_mod

end OMA.Erdos1052Z11PowTwoMod
