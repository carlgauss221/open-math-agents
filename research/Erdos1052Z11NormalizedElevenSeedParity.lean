import Erdos1052OddIndexPowerDivisibility
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NormalizedElevenSeedParity

open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

/-- The normalized eleven seed is an exact quotient and is odd for the
exponent class two modulo four. -/
theorem normalized_eleven_seed_equation_and_odd {e : ℕ} (he : e % 4 = 2) :
    let Y := (1 + 11 ^ e) / 122
    122 * Y = 1 + 11 ^ e ∧ ¬ 2 ∣ Y := by
  let Y := (1 + 11 ^ e) / 122
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he (by decide : Odd 1) (one_dvd _))
  have hSeed : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  refine ⟨hSeed, ?_⟩
  have heEven : 2 * (e / 2) = e := by omega
  have hSquare : (11 : ℕ) ^ 2 ≡ 1 [MOD 4] := by decide
  have hPow := hSquare.pow (e / 2)
  rw [← pow_mul, heEven, one_pow] at hPow
  have hMod := hPow.add_left 1
  change (1 + 11 ^ e) % 4 = 2 at hMod
  intro hEven
  obtain ⟨k, hk⟩ := hEven
  change Y = 2 * k at hk
  have hDiv : 4 ∣ 1 + 11 ^ e := ⟨61 * k, by rw [← hSeed, hk]; ring⟩
  have hZero := Nat.dvd_iff_mod_eq_zero.mp hDiv
  omega

#print axioms normalized_eleven_seed_equation_and_odd

end OMA.Erdos1052Z11NormalizedElevenSeedParity
