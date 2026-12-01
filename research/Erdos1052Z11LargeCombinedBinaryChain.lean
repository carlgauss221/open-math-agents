import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11LargeCombinedBinaryChain

set_option exponentiation.threshold 5000

private theorem le_pow_of_mul_pow_le {x t w s : ℕ}
    (hSize : x * 2 ^ t ≤ 2 ^ w) (hExp : w ≤ t + s) : x ≤ 2 ^ s := by
  have hScaled : x * 2 ^ t ≤ 2 ^ s * 2 ^ t := calc
    x * 2 ^ t ≤ 2 ^ w := hSize
    _ ≤ 2 ^ (t + s) := Nat.pow_le_pow_right (by decide) hExp
    _ = 2 ^ s * 2 ^ t := by rw [pow_add, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right hScaled (Nat.pow_pos (by decide))

private theorem small_correction_contradiction {A D t : ℕ}
    (ht : 1 ≤ t) (hA : A ≡ 1 [MOD 2 ^ (t + 1)]) (hD : D ≤ 2 ^ t)
    (hDiv : 2 ^ (t + 1) ∣ A + D) : False := by
  have hTwo : 2 ≤ (2 : ℕ) ^ t := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ht)
  have hSmall : 1 + D < (2 : ℕ) ^ (t + 1) := by
    rw [pow_succ, Nat.mul_comm _ 2]
    omega
  have hMod := hA.add_right D
  change (A + D) % 2 ^ (t + 1) = (1 + D) % 2 ^ (t + 1) at hMod
  rw [Nat.mod_eq_zero_of_dvd hDiv, Nat.mod_eq_of_lt hSmall] at hMod
  omega

private theorem exists_binary_chain_corrections {A P q r u v : ℕ}
    (hPPos : 0 < P) (hPDvd : P ∣ A) (hQPos : 0 < q) (hrOdd : Odd r)
    (hq : q ∣ P + 1) (hr : r ∣ q + 1) (hu : 2 ^ u ∣ q + 1) (hv : 2 ^ v ∣ r + 1) :
    ∃ C D E : ℕ, C * 2 ^ (u + v) ≤ 8 * A ∧ D ≤ 2 * C ∧ 2 ^ u ∣ A + D ∧
      E * 2 ^ v ≤ 24 * A ∧ 2 ^ v ∣ A + E := by
  obtain ⟨d, hAeq⟩ := hPDvd
  obtain ⟨c, hPeq⟩ := hq
  obtain ⟨ell, hQeq⟩ := hr
  let C := d * c
  have hdP : d * P = A := (Nat.mul_comm d P).trans hAeq.symm
  have hd : d ≤ A := hdP ▸ Nat.le_mul_of_pos_right d hPPos
  have hc : 0 < c := Nat.pos_of_ne_zero (fun h => by simp [h] at hPeq)
  have hdC : d ≤ C := Nat.le_mul_of_pos_right d hc
  have hellPos : 0 < ell := Nat.pos_of_ne_zero (fun h => by simp [h] at hQeq)
  have hCEll : C ≤ C * ell := Nat.le_mul_of_pos_right C hellPos
  have hCQ : C * q = A + d := calc
    _ = d * (q * c) := by dsimp only [C]; ac_rfl
    _ = d * (P + 1) := congrArg (d * ·) hPeq.symm
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, hdP]
  have hCSize : C ≤ A + d := hCQ ▸ Nat.le_mul_of_pos_right C hQPos
  have hrPos : 0 < r := by
    obtain ⟨z, hz⟩ := hrOdd
    omega
  have hTwoV : (2 : ℕ) ^ v ≤ 2 * r :=
    (Nat.le_of_dvd (Nat.succ_pos r) hv).trans (by omega)
  have huEll : (2 : ℕ) ^ u ∣ ell := by
    rw [hQeq] at hu
    exact ((Nat.coprime_two_left.mpr hrOdd).pow_left u).dvd_of_dvd_mul_left hu
  have hPairPow : (2 : ℕ) ^ (u + v) ≤ 4 * q := calc
    _ = 2 ^ u * 2 ^ v := pow_add _ _ _
    _ ≤ ell * (2 * r) := Nat.mul_le_mul (Nat.le_of_dvd hellPos huEll) hTwoV
    _ = 2 * (r * ell) := by ac_rfl
    _ = 2 * (q + 1) := by rw [← hQeq]
    _ ≤ 4 * q := by omega
  have hCBound : C * 2 ^ (u + v) ≤ 8 * A := calc
    _ ≤ C * (4 * q) := Nat.mul_le_mul_left _ hPairPow
    _ = 4 * (C * q) := by ac_rfl
    _ = 4 * (A + d) := by rw [hCQ]
    _ ≤ 8 * A := by omega
  have hFirst : C * (q + 1) = A + d + C := by rw [Nat.mul_add, Nat.mul_one, hCQ]
  let E := d + C + C * ell
  have hEScale : E ≤ 3 * (C * ell) := by
    have hDSmall := hdC.trans hCEll
    dsimp only [E]
    omega
  have hSecond : C * ell * r = A + d + C := calc
    _ = C * (r * ell) := by ac_rfl
    _ = C * (q + 1) := by rw [← hQeq]
    _ = _ := hFirst
  have hSecondBound : C * ell * r ≤ 4 * A := by rw [hSecond]; omega
  have hEBound : E * 2 ^ v ≤ 24 * A := calc
    _ ≤ E * (2 * r) := Nat.mul_le_mul_left E hTwoV
    _ ≤ (3 * (C * ell)) * (2 * r) := Nat.mul_le_mul_right _ hEScale
    _ = 6 * (C * ell * r) := by
      rw [show (6 : ℕ) = 3 * 2 by decide]
      ac_rfl
    _ ≤ 6 * (4 * A) := Nat.mul_le_mul_left _ hSecondBound
    _ = 24 * A := by rw [← Nat.mul_assoc]
  have hDvdFirst : (2 : ℕ) ^ u ∣ A + (d + C) := by
    rw [← Nat.add_assoc, ← hFirst]
    exact Nat.dvd_mul_left_of_dvd hu C
  have hIdentity : A + E = (C * ell) * (r + 1) := by
    rw [Nat.mul_add, Nat.mul_one, hSecond]
    dsimp only [E]
    omega
  have hDvdSecond : (2 : ℕ) ^ v ∣ A + E := by
    rw [hIdentity]
    exact Nat.dvd_mul_left_of_dvd hv _
  exact ⟨C, d + C, E, hCBound, by omega, hDvdFirst, hEBound, hDvdSecond⟩

/-- A two-step successor chain from a divisor of the binary block cannot
carry the given combined binary weight. -/
theorem no_binary_successor_chain_of_large_combined_weight {A P q r k u v : ℕ}
    (hk : 1328 ≤ k) (hW : 3 * k ≤ u + v + 1913)
    (hAPos : 0 < A) (hA : A ≤ 2 ^ (2 * k + 2)) (hAmod : A ≡ 1 [MOD 2 ^ 1184])
    (hPPos : 0 < P) (hPDvd : P ∣ A) (hQPos : 0 < q) (hrOdd : Odd r)
    (hq : q ∣ P + 1) (hr : r ∣ q + 1) (hu : 2 ^ u ∣ q + 1) (hv : 2 ^ v ∣ r + 1) :
    False := by
  obtain ⟨C, D, E, hCBound, hDBound, hDvdFirst, hEBound, hDvdSecond⟩ :=
    exists_binary_chain_corrections hPPos hPDvd hQPos hrOdd hq hr hu hv
  have hCScale : C * 2 ^ (u + v) ≤ 2 ^ (2 * k + 5) := calc
    _ ≤ 8 * A := hCBound
    _ ≤ 8 * 2 ^ (2 * k + 2) := Nat.mul_le_mul_left _ hA
    _ = _ := by
      rw [show 2 * k + 5 = 3 + (2 * k + 2) by omega, pow_add (2 : ℕ) 3 (2 * k + 2),
        show (2 : ℕ) ^ 3 = 8 by decide]
  have hC : C ≤ (2 : ℕ) ^ 590 := le_pow_of_mul_pow_le hCScale (by omega)
  have hD : D ≤ (2 : ℕ) ^ 591 :=
    hDBound.trans ((Nat.mul_le_mul_left 2 hC).trans (by decide +kernel))
  have hU : u ≤ 591 := by
    by_cases hSmall : u ≤ 591
    · exact hSmall
    · exfalso
      have hDiv : (2 : ℕ) ^ 592 ∣ A + D :=
        (pow_dvd_pow 2 (show 592 ≤ u by omega)).trans hDvdFirst
      have hMod := hAmod.of_dvd (pow_dvd_pow 2 (by decide : 592 ≤ 1184))
      exact small_correction_contradiction (t := 591) (by decide) hMod hD hDiv
  have hEScale : E * 2 ^ v < 2 ^ (2 * k + 7) := calc
    _ ≤ 24 * A := hEBound
    _ < 32 * A := Nat.mul_lt_mul_of_pos_right (by decide) hAPos
    _ ≤ 32 * 2 ^ (2 * k + 2) := Nat.mul_le_mul_left _ hA
    _ = _ := by
      rw [show 2 * k + 7 = 5 + (2 * k + 2) by omega, pow_add (2 : ℕ) 5 (2 * k + 2),
        show (2 : ℕ) ^ 5 = 32 by decide]
  have hE : E ≤ (2 : ℕ) ^ 1183 := le_pow_of_mul_pow_le hEScale.le (by omega)
  have hDiv : (2 : ℕ) ^ 1184 ∣ A + E :=
    (pow_dvd_pow 2 (show 1184 ≤ v by omega)).trans hDvdSecond
  exact small_correction_contradiction (t := 1183) (by decide) hAmod hE hDiv

private theorem correction_residue_contradiction {Y D M K : ℕ}
    (hPos : 0 < Y % M) (hGap : Y % M + K < M) (hD : D ≤ K)
    (hDvd : M ∣ Y + D) : False := by
  have hLt : Y % M + D < M := (Nat.add_le_add_left hD _).trans_lt hGap
  have hDLt : D < M := (Nat.le_add_left _ _).trans_lt hLt
  have hRem : (Y + D) % M = Y % M + D := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hDLt, Nat.mod_eq_of_lt hLt]
  rw [Nat.mod_eq_zero_of_dvd hDvd] at hRem
  omega

/-- The normalized eleven seeds at exponents 1138 and 1174 cannot supply
a two-step chain of combined binary successor weight at least 3403. -/
theorem eleven_seed_successor_chain_impossible_1138_1174 {e d y q r u v : ℕ}
    (he : e = 1138 ∨ e = 1174) (hWeight : 3403 ≤ u + v)
    (hy : 0 < y) (hSeed : d * y = (1 + 11 ^ e) / 122)
    (hQPos : 0 < q) (hrOdd : Odd r) (hq : q ∣ y + 1) (hr : r ∣ q + 1)
    (hu : (2 : ℕ) ^ u ∣ q + 1) (hv : (2 : ℕ) ^ v ∣ r + 1) : False := by
  let Y : ℕ := (1 + 11 ^ e) / 122
  have hyDvd : y ∣ Y := ⟨d, hSeed.symm.trans (Nat.mul_comm d y)⟩
  obtain ⟨C, D, E, hCBound, hDBound, hDvdFirst, hEBound, hDvdSecond⟩ :=
    exists_binary_chain_corrections hy hyDvd hQPos hrOdd hq hr hu hv
  obtain ⟨hYCap, hFirstPos, hFirstGap, hSecondPos, hSecondGap⟩ :
      Y ≤ 2 ^ 4055 ∧ 0 < Y % 2 ^ 700 ∧ Y % 2 ^ 700 + 2 ^ 656 < 2 ^ 700 ∧
        0 < Y % 2 ^ 1400 ∧ Y % 2 ^ 1400 + 2 ^ 1356 < 2 ^ 1400 := by
    rcases he with rfl | rfl <;> decide +kernel
  have hCScale : C * 2 ^ (u + v) ≤ 2 ^ 4058 :=
    hCBound.trans ((Nat.mul_le_mul_left 8 hYCap).trans (by decide +kernel))
  have hC : C ≤ (2 : ℕ) ^ 655 := le_pow_of_mul_pow_le hCScale (by omega)
  have hD : D ≤ (2 : ℕ) ^ 656 :=
    hDBound.trans ((Nat.mul_le_mul_left 2 hC).trans (by decide +kernel))
  have hU : u ≤ 699 := by
    by_cases hSmall : u ≤ 699
    · exact hSmall
    · exfalso
      have hDiv : (2 : ℕ) ^ 700 ∣ Y + D :=
        (pow_dvd_pow 2 (show 700 ≤ u by omega)).trans hDvdFirst
      exact correction_residue_contradiction hFirstPos hFirstGap hD hDiv
  have hEScale : E * 2 ^ v ≤ 2 ^ 4060 :=
    hEBound.trans ((Nat.mul_le_mul_left 24 hYCap).trans (by decide +kernel))
  have hE : E ≤ (2 : ℕ) ^ 1356 := le_pow_of_mul_pow_le hEScale (by omega)
  have hDiv : (2 : ℕ) ^ 1400 ∣ Y + E :=
    (pow_dvd_pow 2 (show 1400 ≤ v by omega)).trans hDvdSecond
  exact correction_residue_contradiction hSecondPos hSecondGap hE hDiv

#print axioms no_binary_successor_chain_of_large_combined_weight
#print axioms eleven_seed_successor_chain_impossible_1138_1174

end OMA.Erdos1052Z11LargeCombinedBinaryChain
