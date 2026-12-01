import Erdos1052Z11NearSophieSuccessorRows
import Erdos1052Z11FourSophieBinaryBlocks
import Mathlib.FieldTheory.Finite.Basic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSophieFermatSign

open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalization sophieNormalizedBlock)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private normalization_pos five_dvd_sophie_plus_iff from Erdos1052Z11NearSophieSuccessorRows
open private sophie_product from Erdos1052Z11FourSophieBinaryBlocks

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

private theorem normalization_dvd_sophie_raw {s : ℕ} {sign : Bool}
    (hs : s % 8 = 1 ∨ s % 8 = 3) :
    sophieNormalization s sign ∣ (if sign then sophiePlus s else sophieMinus s) := by
  have hPlus := five_dvd_sophie_plus_iff hs
  cases sign
  · rcases hs with hOne | hThree
    · simp [sophieNormalization, hOne]
    · have hsOdd : Odd s := Nat.odd_iff.mpr (by omega)
      have hRaw : (2 : ℕ) ^ (2 * s) + 1 = sophieMinus s * sophiePlus s := sophie_product hsOdd
      have hPair : (5 : ℕ) ∣ sophieMinus s * sophiePlus s :=
        hRaw ▸ five_dvd_binary_seed (m := 2 * s) (by omega)
      have hNoPlus : ¬ (5 : ℕ) ∣ sophiePlus s := fun h => by have := hPlus.mp h; omega
      have hFive := ((by decide : Nat.Prime 5).dvd_mul.mp hPair).resolve_right hNoPlus
      simpa only [sophieNormalization, Bool.false_eq_true, if_false, hThree, if_true] using hFive
  · rcases hs with hOne | hThree
    · simpa only [sophieNormalization, if_true, hOne] using hPlus.mpr hOne
    · simp [sophieNormalization, hThree]

/-- Compare the two power-of-two residues in the sign-specific Fermat identity. -/
def sophieFermatResidueCheck (s : ℕ) (sign : Bool) (u v : ℕ) : Bool :=
  let q := sophieNormalizedBlock s sign
  let shift := (3 : ℕ) ^ (sophieNormalization s sign - 1)
  if sign then decide ((u * v) % q ≠ shift % q)
  else decide (u % q ≠ (v * shift) % q)

/-- A failed signed residue identity makes the normalized Sophie block composite.
The two residues can be checked independently by repeated squaring. -/
theorem not_prime_of_sophie_fermat_residue_check {s u v : ℕ} {sign : Bool}
    (hs : s % 8 = 1 ∨ s % 8 = 3) :
    let q := sophieNormalizedBlock s sign
    3 < q →
      u ≡ (3 : ℕ) ^ (2 ^ s) [MOD q] →
      v ≡ (3 : ℕ) ^ (2 ^ ((s + 1) / 2)) [MOD q] →
      sophieFermatResidueCheck s sign u v = true →
      ¬ q.Prime := by
  intro q hq hU hV hCheck hPrime
  let c := sophieNormalization s sign
  let k := (s + 1) / 2
  have hc : 0 < c := normalization_pos s sign
  have hRaw : c * q = if sign then sophiePlus s else sophieMinus s :=
    Nat.mul_div_cancel' (normalization_dvd_sophie_raw hs)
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
    change decide (u % q ≠ (v * 3 ^ (c - 1)) % q) = true at hCheck
    exact (of_decide_eq_true hCheck)
      (hU.trans (hIdentity.trans (hV.symm.mul (Nat.ModEq.refl (3 ^ (c - 1))))))
  · change c * q = (2 : ℕ) ^ s + 1 + 2 ^ k at hRaw
    have hExponent : (2 : ℕ) ^ s + 2 ^ k = c * (q - 1) + (c - 1) := by omega
    have hIdentity : (3 : ℕ) ^ (2 ^ s) * 3 ^ (2 ^ k) ≡ 3 ^ (c - 1) [MOD q] := by
      rw [← pow_add, hExponent, pow_add]
      simpa only [one_mul] using hMultiple.mul (Nat.ModEq.refl (3 ^ (c - 1)))
    change decide ((u * v) % q ≠ 3 ^ (c - 1) % q) = true at hCheck
    exact (of_decide_eq_true hCheck) ((hU.mul hV).trans hIdentity)

#print axioms not_prime_of_sophie_fermat_residue_check

end OMA.Erdos1052Z11NearSophieFermatSign
