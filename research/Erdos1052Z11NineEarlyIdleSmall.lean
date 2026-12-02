import Erdos1052Z11NineTwoElevenChainPrefix
import Mathlib.Tactic.ClearExcept

namespace OMA.Erdos1052Z11NineEarlyIdleSmall

open OMA.Erdos1052Z11NineElevenChainValuationCuts (not_dvd_add_of_positive_correction_in_gap)
open private eleven_weight_dvd_complement_succ from Erdos1052Z11NineThreeElevenHighCases
open private supplier_weight_two_of_idle_weight from Erdos1052Z11NineTwoElevenChainPrefix

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 5000

/-- The correction to the eleven seed bounds the two successor weights once
its idle factor has a short successor. -/
theorem nine_early_idle_small_weights {y z r e j k ell w A D F : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F) (hCap : A * D * F ≤ 2 ^ 1344)
    (hJ : j + k + ell ≤ e) (hj : j = padicValNat 11 (y + 1))
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hY : y + 1 = 2 * 11 ^ j * A * r) (hZ : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ w * 11 ^ ell * F) (hzSmall : z + 1 ≤ 2 ^ 1401)
    (hGap : (11 : ℕ) ^ e % 2 ^ 2784 + 2 ^ 2760 < 2 ^ 2784) :
    w ≤ 2783 ∧ ell ≤ k + 391 ∧ (k ≤ 2 → j + k + ell ≤ 787) ∧ (3 ≤ k → j = 2) := by
  let K : ℕ := 1 + 122 * z * (2 * 11 ^ j * A + 1)
  have hAD : A * D ≤ (2 : ℕ) ^ 1344 := (Nat.le_mul_of_pos_right _ hF).trans hCap
  have hAbound : A ≤ (2 : ℕ) ^ 1344 := (Nat.le_mul_of_pos_right _ hD).trans hAD
  have hDbound : D ≤ (2 : ℕ) ^ 1344 := (Nat.le_mul_of_pos_left _ hA).trans hAD
  have hKpos : 0 < K := Nat.add_pos_left Nat.zero_lt_one _
  have hKidentity : (11 : ℕ) ^ e + K = 244 * 11 ^ j * A * z * (r + 1) := calc
    _ = (1 + 11 ^ e) + 122 * z + 244 * 11 ^ j * A * z := by dsimp only [K]; ring
    _ = 122 * z * (y + 1) + 244 * 11 ^ j * A * z := by rw [← hRaw]; ring
    _ = _ := by rw [hY]; ring
  have hKdvd : (11 : ℕ) ^ (j + ell) ∣ K := by
    have hExp : j + ell ≤ e := by
      clear * - hJ
      omega
    apply (Nat.dvd_add_iff_right (pow_dvd_pow 11 hExp)).mpr
    rw [hKidentity, hR]
    refine ⟨244 * A * z * 2 ^ w * F, ?_⟩
    rw [pow_add]
    ring
  have hzBound : z ≤ 2 * 11 ^ k * D := (Nat.le_succ z).trans_eq hZ
  have hFactor : 2 * (11 : ℕ) ^ j * A + 1 ≤ 3 * (11 ^ j * A) := by
    rw [Nat.mul_assoc 2]
    have hPos : 0 < (11 : ℕ) ^ j * A := by positivity
    clear * - hPos
    omega
  have hKbound : K ≤ 733 * (A * D) * 11 ^ (j + k) := calc
    K ≤ 1 + 122 * (2 * 11 ^ k * D) * (3 * (11 ^ j * A)) :=
      Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 122 hzBound) hFactor) 1
    _ = 1 + 732 * ((A * D) * 11 ^ (j + k)) := by rw [pow_add]; ring
    _ ≤ 733 * ((A * D) * 11 ^ (j + k)) := by
      have hPos : 0 < (A * D) * (11 : ℕ) ^ (j + k) := by positivity
      clear * - hPos
      omega
    _ = _ := (Nat.mul_assoc _ _ _).symm
  have hKglobal : K ≤ 733 * (2 : ℕ) ^ 1344 * 11 ^ (j + k) :=
    hKbound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hAD))
  have hEll : ell ≤ k + 391 := by
    have hUpper : K < (11 : ℕ) ^ (j + k + 392) := calc
      _ ≤ _ := hKglobal
      _ < (11 : ℕ) ^ 392 * 11 ^ (j + k) :=
        Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)
      _ = _ := by rw [← pow_add, Nat.add_comm 392]
    have hPow : (11 : ℕ) ^ (j + ell) < 11 ^ (j + k + 392) :=
      (Nat.le_of_dvd hKpos hKdvd).trans_lt hUpper
    have hStrict : j + ell < j + k + 392 :=
      (Nat.pow_lt_pow_iff_right (by decide : (1 : ℕ) < 11)).mp hPow
    clear * - hStrict
    omega
  have hYdvd : (11 : ℕ) ^ j ∣ y + 1 := by
    rw [hY]
    exact (((dvd_refl _).mul_left 2).mul_right A).mul_right r
  have hZdvd : (11 : ℕ) ^ k ∣ z + 1 := by
    rw [hZ]
    exact ((dvd_refl _).mul_left 2).mul_right D
  have hBigK (hk : 3 ≤ k) : j = 2 := by
    have hComm : (122 * y) * z = 1 + (11 : ℕ) ^ e := (Nat.mul_assoc _ _ _).trans hRaw
    have hke : k ≤ e := by
      clear * - hJ
      omega
    exact supplier_weight_two_of_idle_weight hk
      (eleven_weight_dvd_complement_succ hke hComm hZdvd) hj
  have hJBound : j ≤ k + 390 := by
    have hComm : (122 * z) * y = 1 + (11 : ℕ) ^ e := by
      rw [Nat.mul_assoc, Nat.mul_comm z y, hRaw]
    have hje : j ≤ e := by
      clear * - hJ
      omega
    have hDiv : (11 : ℕ) ^ j ∣ 122 * z + 1 :=
      eleven_weight_dvd_complement_succ hje hComm hYdvd
    have hUpper : 122 * z + 1 < (11 : ℕ) ^ (k + 391) := calc
      _ < 122 * (z + 1) := by
        clear * - z
        omega
      _ = 244 * D * 11 ^ k := by rw [hZ]; ring
      _ ≤ 244 * (2 : ℕ) ^ 1344 * 11 ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hDbound)
      _ < (11 : ℕ) ^ 391 * 11 ^ k := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)
      _ = _ := by rw [← pow_add, Nat.add_comm 391]
    have hPos : 0 < 122 * z + 1 := Nat.succ_pos _
    have hPow : (11 : ℕ) ^ j < 11 ^ (k + 391) := (Nat.le_of_dvd hPos hDiv).trans_lt hUpper
    have hStrict : j < k + 391 := (Nat.pow_lt_pow_iff_right (by decide : (1 : ℕ) < 11)).mp hPow
    clear * - hStrict
    omega
  have hKwidth : K < (2 : ℕ) ^ 2760 := by
    by_cases hk : k ≤ 2
    · have hExp : j + k ≤ 394 := by
        clear * - hk hJBound
        omega
      calc
        K ≤ 733 * (2 : ℕ) ^ 1344 * 11 ^ (j + k) := hKglobal
        _ ≤ 733 * (2 : ℕ) ^ 1344 * 11 ^ 394 := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) hExp)
        _ < _ := by decide +kernel
    have hzLe : z ≤ (2 : ℕ) ^ 1401 := (Nat.le_succ z).trans hzSmall
    calc
      K = 1 + 122 * z * (242 * A + 1) := by
        dsimp only [K]
        rw [hBigK (Nat.lt_of_not_ge hk), show (2 : ℕ) * 11 ^ 2 = 242 by decide]
      _ ≤ 1 + 122 * (2 : ℕ) ^ 1401 * (242 * 2 ^ 1344 + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ hzLe)
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ hAbound) 1)) 1
      _ < _ := by decide +kernel
  have hSmallK (hk : k ≤ 2) : j + k + ell ≤ 787 := by
    clear * - hk hJBound hEll
    omega
  refine ⟨?_, hEll, hSmallK, hBigK⟩
  by_contra! hw
  apply not_dvd_add_of_positive_correction_in_gap hKpos hKwidth hGap
  rw [hKidentity, hR]
  exact (((pow_dvd_pow 2 hw).mul_right _).mul_right _).mul_left _

#print axioms nine_early_idle_small_weights

end OMA.Erdos1052Z11NineEarlyIdleSmall
