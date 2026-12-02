import Erdos1052Z11NineElevenChainValuationCuts
import Erdos1052Z11NineSharedElevenCongruence
import Erdos1052Z11NineSharedElevenGaps
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NineSharedElevenSmallIdle

open OMA.Erdos1052Z11NineElevenChainValuationCuts (not_dvd_add_of_positive_correction_in_gap)
open OMA.Erdos1052Z11NineSharedElevenCongruence
  (nine_shared_eleven_no_congruence_215 nine_shared_eleven_no_congruence_272)
open OMA.Erdos1052Z11NineSharedElevenGaps (nine_shared_eleven_gap_452 nine_shared_eleven_gap_2292)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 5000

private theorem mul_modEq_one_of_dvd_succ {m r t : ℕ}
    (hr : m ∣ r + 1) (ht : m ∣ t + 1) : r * t ≡ 1 [MOD m] := by
  have hLeft : r * t + ((r + 1) + (t + 1)) ≡ r * t [MOD m] := by
    simpa only [Nat.add_zero] using (hr.modEq_zero_nat.add ht.modEq_zero_nat).add_left (r * t)
  have hRight : 1 + (r + 1) * (t + 1) ≡ 1 [MOD m] := by
    simpa only [Nat.add_zero] using (hr.mul_right (t + 1)).modEq_zero_nat.add_left 1
  rw [show r * t + ((r + 1) + (t + 1)) = 1 + (r + 1) * (t + 1) by ring] at hLeft
  exact hLeft.symm.trans hRight

/-- The two residue gaps and the bounded congruences exclude a small idle successor. -/
theorem nine_shared_eleven_small_idle {y z r t e j k ell h alpha beta A D F H : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F) (hH : 0 < H)
    (hr : 0 < r) (ht : 0 < t) (hP : A * D * F * H ≤ 2 ^ 203)
    (heLo : 798 ≤ e) (heHi : e ≤ 3362) (he4 : e % 4 = 2)
    (hJ : j + k + ell + h ≤ e) (hWLo : 2743 ≤ alpha + beta) (hWHi : alpha + beta ≤ 4933)
    (hLow : k ≤ 2 → j + k ≤ 64 ∧ j ≤ 62) (hHigh : 3 ≤ k → j = 2)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e) (hy : y + 1 = 2 * 11 ^ j * A * r * t)
    (hz : z + 1 = 2 * 11 ^ k * D) (hR : r + 1 = 2 ^ alpha * 11 ^ ell * F)
    (hT : t + 1 = 2 ^ beta * 11 ^ h * H) (hSmall : z + 1 ≤ 2 ^ 226) : False := by
  let L := 244 * (11 : ℕ) ^ j * A * z
  let Q := 122 * z + 1
  let B := L - Q
  let g := 244 * 121 * (2 : ℕ) ^ 429
  have hzPos : 0 < z := by
    by_contra! hzZero
    have hFalse : 0 = 1 + (11 : ℕ) ^ e := by
      simpa only [show z = 0 by omega, Nat.mul_zero] using hRaw
    exact (Nat.add_pos_left (by decide : 0 < (1 : ℕ)) (11 ^ e)).ne hFalse
  have hzSmall : z ≤ (2 : ℕ) ^ 226 := (Nat.le_succ z).trans hSmall
  have hzCap : z ≤ 2 * 11 ^ k * D := (Nat.le_succ z).trans_eq hz
  have hQPos : 0 < Q := Nat.succ_pos _
  have hQCap : Q ≤ 122 * 2 ^ 226 + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hzSmall) _
  have hQL : Q < L := calc
    Q < 244 * z := by dsimp only [Q]; omega
    _ = 244 * 1 * z := by simp
    _ ≤ 244 * (11 ^ j * A) * z :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.succ_le_of_lt (Nat.mul_pos (Nat.pow_pos (by decide)) hA)))
    _ = L := by dsimp only [L]; ac_rfl
  have hLPos : 0 < L := hQPos.trans hQL
  have hBPos : 0 < B := Nat.sub_pos_of_lt hQL
  have hBQ : B + Q = L := Nat.sub_add_cancel hQL.le
  have hBL : B < L := by omega
  have hIdentity : (11 : ℕ) ^ e + Q = L * r * t := calc
    _ = (1 + 11 ^ e) + 122 * z := by dsimp only [Q]; ring
    _ = 122 * z * (y + 1) := by rw [← hRaw]; ring
    _ = _ := by rw [hy]; dsimp only [L]; ring
  have hLkLow (u : ℕ) (hADu : A * D * u ≤ (2 : ℕ) ^ 203) (hk : k ≤ 2) :
      L * u ≤ 488 * 2 ^ 203 * 11 ^ 64 := calc
    _ ≤ 244 * 11 ^ j * A * (2 * 11 ^ k * D) * u :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hzCap)
    _ = 488 * (A * D * u) * 11 ^ (j + k) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hADu)
      (Nat.pow_le_pow_right (by decide) (hLow hk).1)
  have hLu (u : ℕ) (hADu : A * D * u ≤ (2 : ℕ) ^ 203) : L * u ≤ g := by
    by_cases hk : k ≤ 2
    · exact (hLkLow u hADu hk).trans (by dsimp only [g]; decide +kernel)
    have hAu : A * u ≤ (2 : ℕ) ^ 203 := calc
      _ ≤ A * u * D := Nat.le_mul_of_pos_right _ hD
      _ = A * D * u := by ac_rfl
      _ ≤ _ := hADu
    calc
      _ = (244 * 121) * (A * u) * z := by
        dsimp only [L]
        rw [hHigh (by omega : 3 ≤ k), show (11 : ℕ) ^ 2 = 121 by decide]
        ac_rfl
      _ ≤ (244 * 121) * 2 ^ 203 * 2 ^ 226 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hAu) hzSmall
      _ = g := by dsimp only [g]; rw [Nat.mul_assoc, ← pow_add]
  have hAD : A * D ≤ (2 : ℕ) ^ 203 :=
    ((Nat.le_mul_of_pos_right _ hF).trans (Nat.le_mul_of_pos_right _ hH)).trans hP
  have hADOne : A * D * 1 ≤ (2 : ℕ) ^ 203 := by simpa only [Nat.mul_one] using hAD
  have hBG : B < g := hBL.trans_le (by simpa only [Nat.mul_one] using hLu 1 hADOne)
  have hGap452 : g < (11 : ℕ) ^ e % 2 ^ 452 := nine_shared_eleven_gap_452 heLo heHi he4
  have hNotBoth (hAlpha : 452 ≤ alpha) (hBeta : 452 ≤ beta) : False := by
    have hRd : (2 : ℕ) ^ 452 ∣ r + 1 := by
      rw [hR]
      exact ((pow_dvd_pow 2 hAlpha).mul_right _).mul_right _
    have hTd : (2 : ℕ) ^ 452 ∣ t + 1 := by
      rw [hT]
      exact ((pow_dvd_pow 2 hBeta).mul_right _).mul_right _
    have hMod : (11 : ℕ) ^ e ≡ B [MOD 2 ^ 452] := by
      apply Nat.ModEq.add_right_cancel' Q
      rw [hIdentity, hBQ]
      simpa only [Nat.mul_assoc, Nat.mul_one] using (mul_modEq_one_of_dvd_succ hRd hTd).mul_left L
    have hBRem : B % 2 ^ 452 = B := Nat.mod_eq_of_lt
      (hBG.trans (hGap452.trans (Nat.mod_lt _ (by positivity))))
    exact (hBG.trans hGap452).ne (Eq.trans hMod hBRem).symm
  have oriented {r' t' l' h' alpha' beta' F' H' : ℕ}
      (hF' : 0 < F') (hH' : 0 < H') (ht' : 0 < t') (hP' : A * D * F' * H' ≤ 2 ^ 203)
      (hh'e : h' ≤ e) (hAlphaLo : 2292 ≤ alpha') (hAlphaHi : alpha' ≤ 4933)
      (hBetaHi : beta' ≤ 451) (hId : (11 : ℕ) ^ e + Q = L * r' * t')
      (hR' : r' + 1 = 2 ^ alpha' * 11 ^ l' * F')
      (hT' : t' + 1 = 2 ^ beta' * 11 ^ h' * H') : False := by
    have hh' : 402 ≤ h' := by
      by_contra! hhSmall
      let K := L * t' + Q
      let width := g * 2 ^ 451 * 11 ^ 401 + (122 * 2 ^ 226 + 1)
      have hADH : A * D * H' ≤ (2 : ℕ) ^ 203 := calc
        _ ≤ A * D * H' * F' := Nat.le_mul_of_pos_right _ hF'
        _ = A * D * F' * H' := by ac_rfl
        _ ≤ _ := hP'
      have hKPos : 0 < K := Nat.add_pos_left (Nat.mul_pos hLPos ht') _
      have hKCap : K < width := calc
        _ < L * (t' + 1) + Q := Nat.add_lt_add_right
          (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hLPos) _
        _ = (L * H') * (2 ^ beta' * 11 ^ h') + Q := by rw [hT']; ac_rfl
        _ ≤ g * (2 ^ 451 * 11 ^ 401) + (122 * 2 ^ 226 + 1) :=
          Nat.add_le_add (Nat.mul_le_mul (hLu H' hADH) (Nat.mul_le_mul
            (Nat.pow_le_pow_right (by decide) hBetaHi)
            (Nat.pow_le_pow_right (by decide) (by omega)))) hQCap
        _ = width := by dsimp only [width]; rw [← Nat.mul_assoc]
      have hKId : (11 : ℕ) ^ e + K = L * t' * (r' + 1) := calc
        _ = (11 ^ e + Q) + L * t' := by dsimp only [K]; ac_rfl
        _ = _ := by rw [hId]; ring
      have hKd : (2 : ℕ) ^ 2292 ∣ 11 ^ e + K := by
        rw [hKId, hR']
        exact (((pow_dvd_pow 2 hAlphaLo).mul_right _).mul_right _).mul_left _
      exact not_dvd_add_of_positive_correction_in_gap hKPos hKCap
        (by simpa only [width, g, Nat.add_assoc] using nine_shared_eleven_gap_2292 heLo heHi he4) hKd
    have hTd : (11 : ℕ) ^ h' ∣ t' + 1 := by
      rw [hT']
      exact ((dvd_refl _).mul_left _).mul_right _
    have hDiv : (11 : ℕ) ^ h' ∣ 11 ^ e + (L * r' + Q) := by
      rw [show (11 : ℕ) ^ e + (L * r' + Q) = L * r' * (t' + 1) by
        calc
          _ = (11 ^ e + Q) + L * r' := by ac_rfl
          _ = _ := by rw [hId]; ring]
      exact hTd.mul_left _
    have hDiff : (11 : ℕ) ^ h' ∣ L * r' + Q :=
      (Nat.dvd_add_iff_right (n := L * r' + Q) (pow_dvd_pow 11 hh'e)).mpr hDiv
    have hResidue : L * (r' + 1) ≡ B [MOD 11 ^ h'] := by
      have hSum : L * (r' + 1) = B + (L * r' + Q) := by
        calc
          _ = L * r' + L := by ring
          _ = _ := by rw [← hBQ]; ac_rfl
      rw [hSum]
      simpa only [Nat.add_zero] using hDiff.modEq_zero_nat.add_left B
    have hLBound {n : ℕ} (hn : n ≤ h') (hBound : B < (11 : ℕ) ^ n) : l' < n := by
      by_contra! hlLarge
      have hScaleDvd : (11 : ℕ) ^ n ∣ L * (r' + 1) := by
        rw [hR']
        exact (((pow_dvd_pow 11 hlLarge).mul_left _).mul_right _).mul_left _
      have hBDvd := Nat.modEq_zero_iff_dvd.mp
        ((hResidue.of_dvd (pow_dvd_pow 11 hn)).symm.trans hScaleDvd.modEq_zero_nat)
      exact hBound.not_ge (Nat.le_of_dvd hBPos hBDvd)
    have hLEll : l' < 129 := hLBound (by omega) (hBG.trans (by dsimp only [g]; decide +kernel))
    have hjLe : j ≤ 62 := by
      by_cases hk : k ≤ 2
      · exact (hLow hk).2
      rw [hHigh (by omega : 3 ≤ k)]
      decide
    have hjEll : j + l' ≤ h' := by omega
    let X := 244 * z * A * F'
    let V := B / 11 ^ (j + l')
    have hXPos : 0 < X := by dsimp only [X]; positivity
    have hScaled : L * (r' + 1) = 11 ^ (j + l') * (X * 2 ^ alpha') := by
      rw [hR', pow_add]
      dsimp only [L, X]
      ring
    have hBDvd : (11 : ℕ) ^ (j + l') ∣ B := by
      have hScaleDvd : (11 : ℕ) ^ (j + l') ∣ L * (r' + 1) := by
        rw [hScaled]
        exact dvd_mul_right _ _
      exact Nat.modEq_zero_iff_dvd.mp
        ((hResidue.of_dvd (pow_dvd_pow 11 hjEll)).symm.trans hScaleDvd.modEq_zero_nat)
    have hVEq : 11 ^ (j + l') * V = B := Nat.mul_div_cancel' hBDvd
    have hVPos : 0 < V := Nat.div_pos (Nat.le_of_dvd hBPos hBDvd) (by positivity)
    have hVLe : V ≤ X := by
      apply Nat.le_of_mul_le_mul_left (c := (11 : ℕ) ^ (j + l')) _ (by positivity)
      calc
        _ = B := hVEq
        _ ≤ L := hBL.le
        _ = 11 ^ j * (244 * z * A) := by dsimp only [L]; ac_rfl
        _ ≤ 11 ^ (j + l') * X := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_right j l')) (Nat.le_mul_of_pos_right _ hF')
    have hScaledMod : (11 : ℕ) ^ (j + l') * (X * 2 ^ alpha') ≡ 11 ^ (j + l') * V
        [MOD 11 ^ (j + l') * 11 ^ (h' - (j + l'))] := by
      rw [← pow_add, Nat.add_sub_of_le hjEll, ← hScaled, hVEq]
      exact hResidue
    have hMod := Nat.ModEq.mul_left_cancel' (by positivity : (11 : ℕ) ^ (j + l') ≠ 0) hScaledMod
    have hADF : A * D * F' ≤ (2 : ℕ) ^ 203 := (Nat.le_mul_of_pos_right _ hH').trans hP'
    by_cases hk : k ≤ 2
    · have hBLow : B < (11 : ℕ) ^ 126 := calc
        _ < L := hBL
        _ ≤ 488 * 2 ^ 203 * 11 ^ 64 := by simpa only [Nat.mul_one] using hLkLow 1 hADOne hk
        _ < _ := by decide +kernel
      have hEllLow := hLBound (by omega) hBLow
      have hExp : 215 ≤ h' - (j + l') := by have := (hLow hk).2; omega
      have hXCap : X ≤ 244 * 2 ^ 211 := calc
        _ ≤ 244 * (2 * 11 ^ k * D) * A * F' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hzCap))
        _ = 488 * (A * D * F') * 11 ^ k := by ring
        _ ≤ 488 * 2 ^ 203 * 11 ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hADF) (Nat.pow_le_pow_right (by decide) hk)
        _ ≤ _ := by decide +kernel
      exact nine_shared_eleven_no_congruence_215 hAlphaLo hAlphaHi hXPos hXCap hVPos
        (hVLe.trans hXCap) (hMod.of_dvd (pow_dvd_pow 11 hExp))
    have hExp : 272 ≤ h' - (j + l') := by have := hHigh (by omega : 3 ≤ k); omega
    have hAF : A * F' ≤ (2 : ℕ) ^ 203 := calc
      _ ≤ A * F' * D := Nat.le_mul_of_pos_right _ hD
      _ = A * D * F' := by ac_rfl
      _ ≤ _ := hADF
    have hXCap : X ≤ 244 * 2 ^ 429 := calc
      _ = 244 * (A * F') * z := by dsimp only [X]; ac_rfl
      _ ≤ 244 * 2 ^ 203 * 2 ^ 226 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hAF) hzSmall
      _ = _ := by rw [Nat.mul_assoc, ← pow_add]
    exact nine_shared_eleven_no_congruence_272 hAlphaLo hAlphaHi hXPos hXCap hVPos
      (hVLe.trans hXCap) (hMod.of_dvd (pow_dvd_pow 11 hExp))
  by_cases hBeta : beta ≤ 451
  · exact oriented hF hH ht hP (by omega) (by omega) (by omega) hBeta hIdentity hR hT
  have hAlpha : alpha ≤ 451 := by
    by_contra! hAlpha
    exact hNotBoth hAlpha (by omega)
  have hPSwap : A * D * H * F ≤ (2 : ℕ) ^ 203 :=
    (show A * D * H * F = A * D * F * H by ac_rfl).le.trans hP
  have hIdSwap : (11 : ℕ) ^ e + Q = L * t * r := hIdentity.trans (by ac_rfl)
  exact oriented hH hF hr hPSwap (by omega) (by omega) (by omega) hAlpha hIdSwap hT hR

#print axioms nine_shared_eleven_small_idle

end OMA.Erdos1052Z11NineSharedElevenSmallIdle
