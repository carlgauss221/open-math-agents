import Erdos1052Z11NestedSophieDivisibility
import Erdos1052Z11PowTwoMod
import Mathlib.FieldTheory.Finite.Basic

namespace OMA.Erdos1052Z11NineSophieMidWindowFermatSoundness

open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

/-- The signed Fermat identity uses the scale of the chosen normalized Sophie block. -/
theorem not_prime_of_mid_signed_fermat {s c q u v : ℕ} {sign : Bool}
    (hc : 0 < c) (hRaw : c * q = if sign then sophiePlus s else sophieMinus s)
    (hq : 3 < q) (hU : u ≡ (3 : ℕ) ^ (2 ^ s) [MOD q])
    (hV : v ≡ (3 : ℕ) ^ (2 ^ ((s + 1) / 2)) [MOD q])
    (hCheck : if sign then (u * v) % q ≠ 3 ^ (c - 1) % q
      else u % q ≠ (v * 3 ^ (c - 1)) % q) : ¬ q.Prime := by
  intro hPrime
  let k := (s + 1) / 2
  have hCoprime : (3 : ℕ).Coprime q :=
    (hPrime.coprime_iff_not_dvd.mpr fun hd => hq.not_ge (Nat.le_of_dvd (by decide) hd)).symm
  have hFermat : (3 : ℕ) ^ (q - 1) ≡ 1 [MOD q] :=
    Nat.ModEq.pow_card_sub_one_eq_one hPrime hCoprime
  have hMultiple : (3 : ℕ) ^ (c * (q - 1)) ≡ 1 [MOD q] := by
    rw [Nat.mul_comm c (q - 1), pow_mul]
    simpa only [one_pow] using hFermat.pow c
  have hProduct : c * (q - 1) + c = c * q := by
    rw [← Nat.mul_succ]
    change c * (q - 1 + 1) = c * q
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
  cases sign
  · change c * q = (2 : ℕ) ^ s + 1 - 2 ^ k at hRaw
    have hk : k ≤ s := by dsimp only [k]; omega
    have hShiftLe : (2 : ℕ) ^ k ≤ 2 ^ s + 1 :=
      (Nat.pow_le_pow_right Nat.zero_lt_two hk).trans (Nat.le_add_right _ _)
    have hSum : c * q + 2 ^ k = (2 : ℕ) ^ s + 1 := by
      rw [hRaw, Nat.sub_add_cancel hShiftLe]
    have hExponent : (2 : ℕ) ^ s = c * (q - 1) + 2 ^ k + (c - 1) := by omega
    have hIdentity : (3 : ℕ) ^ (2 ^ s) ≡ 3 ^ (2 ^ k) * 3 ^ (c - 1) [MOD q] := by
      rw [hExponent, pow_add, pow_add]
      simpa only [one_mul] using
        (hMultiple.mul (Nat.ModEq.refl (3 ^ (2 ^ k)))).mul (Nat.ModEq.refl (3 ^ (c - 1)))
    change u % q ≠ (v * 3 ^ (c - 1)) % q at hCheck
    exact hCheck
      (hU.trans (hIdentity.trans (hV.symm.mul (Nat.ModEq.refl (3 ^ (c - 1))))))
  · change c * q = (2 : ℕ) ^ s + 1 + 2 ^ k at hRaw
    have hExponent : (2 : ℕ) ^ s + 2 ^ k = c * (q - 1) + (c - 1) := by omega
    have hIdentity : (3 : ℕ) ^ (2 ^ s) * 3 ^ (2 ^ k) ≡ 3 ^ (c - 1) [MOD q] := by
      rw [← pow_add, hExponent, pow_add]
      simpa only [one_mul] using hMultiple.mul (Nat.ModEq.refl (3 ^ (c - 1)))
    change (u * v) % q ≠ 3 ^ (c - 1) % q at hCheck
    exact hCheck ((hU.mul hV).trans hIdentity)

#print axioms not_prime_of_mid_signed_fermat

end OMA.Erdos1052Z11NineSophieMidWindowFermatSoundness
