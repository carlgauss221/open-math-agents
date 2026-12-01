import Erdos1052Z11EarlyBinarySophieComposites
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSophieSuccessorRows

open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

/-- For the relevant half-indices, exactly one raw Sophie block is divided by five. -/
def sophieNormalization (s : ℕ) (sign : Bool) : ℕ :=
  if sign then (if s % 8 = 1 then 5 else 1) else (if s % 8 = 3 then 5 else 1)

/-- The normalized plus block for `true` and minus block for `false`. -/
def sophieNormalizedBlock (s : ℕ) (sign : Bool) : ℕ :=
  (if sign then sophiePlus s else sophieMinus s) / sophieNormalization s sign

private theorem normalization_pos (s : ℕ) (sign : Bool) :
    0 < sophieNormalization s sign := by
  unfold sophieNormalization
  split <;> split <;> decide

private theorem pow_two_mod_five (k d : ℕ) :
    (2 : ℕ) ^ (4 * k + d) ≡ 2 ^ d [MOD 5] := by
  rw [pow_add, pow_mul]
  simpa only [one_pow, one_mul] using
    ((show (2 : ℕ) ^ 4 ≡ 1 [MOD 5] by decide).pow k).mul (Nat.ModEq.refl (2 ^ d))

private theorem five_dvd_sophie_plus_iff {s : ℕ} (hs : s % 8 = 1 ∨ s % 8 = 3) :
    5 ∣ sophiePlus s ↔ s % 8 = 1 := by
  let k := s / 8
  rcases hs with hOne | hThree
  · have hsEq : s = 4 * (2 * k) + 1 := by dsimp only [k]; omega
    have hShift : (s + 1) / 2 = 4 * k + 1 := by dsimp only [k]; omega
    have hPower : (2 : ℕ) ^ s ≡ 2 ^ 1 [MOD 5] :=
      hsEq.symm ▸ pow_two_mod_five (2 * k) 1
    have hRadical : (2 : ℕ) ^ ((s + 1) / 2) ≡ 2 ^ 1 [MOD 5] :=
      hShift.symm ▸ pow_two_mod_five k 1
    have hz : sophiePlus s ≡ 0 [MOD 5] :=
      ((hPower.add_right 1).add hRadical).trans (by decide)
    exact ⟨fun _ => hOne, fun _ => Nat.modEq_zero_iff_dvd.mp hz⟩
  · have hsEq : s = 4 * (2 * k) + 3 := by dsimp only [k]; omega
    have hShift : (s + 1) / 2 = 4 * k + 2 := by dsimp only [k]; omega
    have hPower : (2 : ℕ) ^ s ≡ 2 ^ 3 [MOD 5] :=
      hsEq.symm ▸ pow_two_mod_five (2 * k) 3
    have hRadical : (2 : ℕ) ^ ((s + 1) / 2) ≡ 2 ^ 2 [MOD 5] :=
      hShift.symm ▸ pow_two_mod_five k 2
    have hPlus : sophiePlus s ≡ 13 [MOD 5] := (hPower.add_right 1).add hRadical
    constructor
    · intro hDvd
      have hZero := hPlus.symm.trans (Nat.modEq_zero_iff_dvd.mpr hDvd)
      exact ((by decide : ¬ (13 : ℕ) ≡ 0 [MOD 5]) hZero).elim
    · omega

theorem sophie_normalized_block_eq {s : ℕ} (hs : s % 8 = 1 ∨ s % 8 = 3)
    (sign : Bool) :
    sophieNormalizedBlock s sign = if sign then plusBlock s else minusBlock s := by
  have hFive := five_dvd_sophie_plus_iff hs
  rcases hs with hOne | hThree <;> cases sign <;>
    simp [sophieNormalizedBlock, sophieNormalization, plusBlock, minusBlock, *]

private def sophieSuccessorResidueCheck (s : ℕ) (sign : Bool) (r : ℕ) : Bool :=
  let c := sophieNormalization s sign
  let modulus := c * r
  let leading := (2 : ℕ) ^ s % modulus
  let shift := (2 : ℕ) ^ ((s + 1) / 2) % modulus
  if sign then decide ((leading + 1 + shift + c) % modulus = 0)
  else decide ((leading + 1 + c) % modulus = shift % modulus)

/-- Check the row's bounds, parity, and modular Sophie successor identity. -/
def sophieSuccessorArithmeticCheck (s : ℕ) (sign : Bool) (r : ℕ) : Bool :=
  decide (r < 907039141 ∧ r % 2 = 1 ∧ r ≠ 11 ∧ s < 2 ^ 17 ∧
    (s % 8 = 1 ∨ s % 8 = 3)) &&
  sophieSuccessorResidueCheck s sign r

/-- Verify the row's arithmetic and the supplier's primality. -/
def sophieSuccessorRowCheck (s : ℕ) (sign : Bool) (r : ℕ) : Bool :=
  sophieSuccessorArithmeticCheck s sign r && decide r.Prime

theorem sophie_successor_checked_of_arithmetic {s : ℕ} {sign : Bool} {r : ℕ}
    (h : sophieSuccessorArithmeticCheck s sign r = true) (hr : r.Prime) :
    sophieSuccessorRowCheck s sign r = true :=
  Bool.and_eq_true_iff.mpr ⟨h, decide_eq_true hr⟩

private theorem dvd_normalized_successor {r x c : ℕ}
    (hc : 0 < c) (h : c * r ∣ x + c) : r ∣ x / c + 1 := by
  obtain ⟨k, hk⟩ := h
  have hDiv := congrArg (fun n : ℕ => n / c) hk
  rw [Nat.add_div_right _ hc, Nat.mul_assoc, Nat.mul_div_cancel_left _ hc] at hDiv
  exact ⟨k, hDiv⟩

private theorem dvd_raw_successor_of_residue {s r : ℕ} {sign : Bool}
    (h : sophieSuccessorResidueCheck s sign r = true) :
    sophieNormalization s sign * r ∣
      (if sign then sophiePlus s else sophieMinus s) + sophieNormalization s sign := by
  cases sign
  · let c := sophieNormalization s false
    let M := c * r
    let z := (s + 1) / 2
    have hz : z ≤ s := by dsimp only [z]; omega
    have ha := Nat.mod_modEq (2 ^ s) M
    have hb := Nat.mod_modEq (2 ^ z) M
    change decide (((2 : ℕ) ^ s % M + 1 + c) % M = (2 ^ z % M) % M) = true at h
    have hResidue : (2 : ℕ) ^ s % M + 1 + c ≡ 2 ^ z % M [MOD M] :=
      of_decide_eq_true h
    have hRaw : (2 : ℕ) ^ s + 1 + c ≡ 2 ^ z [MOD M] :=
      ((ha.add_right 1).add_right c).symm.trans (hResidue.trans hb)
    have hShiftLe : (2 : ℕ) ^ z ≤ (2 : ℕ) ^ s + 1 :=
      (Nat.pow_le_pow_right Nat.zero_lt_two hz).trans (Nat.le_add_right _ _)
    have hExpand : (sophieMinus s + c) + (2 : ℕ) ^ z = (2 : ℕ) ^ s + 1 + c := by
      rw [add_right_comm, sophieMinus]
      exact congrArg (· + c) (Nat.sub_add_cancel hShiftLe)
    have hAdd : (sophieMinus s + c) + (2 : ℕ) ^ z ≡ 0 + (2 : ℕ) ^ z [MOD M] := by
      rw [hExpand, zero_add]
      exact hRaw
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' _ hAdd)
  · let c := sophieNormalization s true
    let M := c * r
    let z := (s + 1) / 2
    have ha := Nat.mod_modEq (2 ^ s) M
    have hb := Nat.mod_modEq (2 ^ z) M
    change decide (((2 : ℕ) ^ s % M + 1 + 2 ^ z % M + c) % M = 0) =
      true at h
    have hResidue : (2 : ℕ) ^ s % M + 1 + 2 ^ z % M + c ≡ 0 [MOD M] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_iff_mod_eq_zero.mpr (of_decide_eq_true h))
    have hRaw : (2 : ℕ) ^ s + 1 + 2 ^ z + c ≡ 0 [MOD M] :=
      (((ha.add_right 1).add hb).add_right c).symm.trans hResidue
    exact Nat.modEq_zero_iff_dvd.mp hRaw

/-- A checked row supplies a small odd prime factor of the normalized block's successor. -/
theorem sophie_successor_row_sound {s r : ℕ} {sign : Bool}
    (hCheck : sophieSuccessorRowCheck s sign r = true) :
    r.Prime ∧ Odd r ∧ r ≠ 11 ∧ r < 907039141 ∧
      r ∣ sophieNormalizedBlock s sign + 1 := by
  obtain ⟨hArithmetic, hPrime⟩ := Bool.and_eq_true_iff.mp hCheck
  obtain ⟨hValid, hResidue⟩ := Bool.and_eq_true_iff.mp hArithmetic
  obtain ⟨hCap, hOdd, hEleven, _, _⟩ := of_decide_eq_true hValid
  exact ⟨of_decide_eq_true hPrime, Nat.odd_iff.mpr hOdd, hEleven, hCap,
    dvd_normalized_successor (normalization_pos s sign) (dvd_raw_successor_of_residue hResidue)⟩

#print axioms sophie_normalized_block_eq
#print axioms sophie_successor_checked_of_arithmetic
#print axioms sophie_successor_row_sound

end OMA.Erdos1052Z11NearSophieSuccessorRows
