import Erdos1052Z11NineDistinctElevenSmallPrefix
import Erdos1052Z11NineBinary7522IdleGap

namespace OMA.Erdos1052Z11NineBinary7522IdleSmall

open OMA.Erdos1052Z11NineBinary7522IdleGap (nine_binary_7522_idle_gap_2576)
open OMA.Erdos1052Z11NineElevenChainValuationCuts (not_dvd_add_of_positive_correction_in_gap)
open private supplier_weight_two_of_idle_weight from Erdos1052Z11NineTwoElevenChainPrefix
open private eleven_weight_dvd_complement_succ from Erdos1052Z11NineThreeElevenHighCases

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 3100

private theorem idle_small_impossible_of_gap {e y z r A D j k : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hCap : A * D ≤ 2 ^ 1180)
    (hExpBudget : j + k ≤ e) (hjWeight : j = padicValNat 11 (y + 1))
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (hRDvd : (2 : ℕ) ^ 2576 ∣ r + 1) (hSmallZ : z + 1 ≤ 2 ^ 1237)
    (hGap : (11 : ℕ) ^ e % 2 ^ 2576 + 2 ^ 2440 < 2 ^ 2576) : False := by
  have hACap : A ≤ 2 ^ 1180 := (Nat.le_mul_of_pos_right _ hD).trans hCap
  have hDCap : D ≤ 2 ^ 1180 := (Nat.le_mul_of_pos_left _ hA).trans hCap
  have hjExp : j ≤ e := by omega
  have hkExp : k ≤ e := by omega
  have hYDiv : (11 : ℕ) ^ j ∣ y + 1 := by
    rw [hy]
    exact (((dvd_refl _).mul_left 2).mul_right A).mul_right r
  have hZDiv : (11 : ℕ) ^ k ∣ z + 1 := by
    rw [hz]
    exact ((dvd_refl _).mul_left 2).mul_right D
  have hRawY : (122 * z) * y = 1 + 11 ^ e := by
    rw [show (122 * z) * y = 122 * (y * z) by ring, hRaw]
  have hRawZ : (122 * y) * z = 1 + 11 ^ e := by rwa [Nat.mul_assoc]
  have hZDvd := eleven_weight_dvd_complement_succ hjExp hRawY hYDiv
  have hYDvd := eleven_weight_dvd_complement_succ hkExp hRawZ hZDiv
  let a : ℕ := 11 ^ j * A
  let K : ℕ := 1 + 122 * z * (2 * a + 1)
  have h11Pos (n : ℕ) : 0 < (11 : ℕ) ^ n := Nat.pow_pos (by decide)
  have haPos : 0 < a := Nat.mul_pos (h11Pos j) hA
  have hyA : y + 1 = 2 * a * r := by rw [hy]; dsimp only [a]; ring
  have hKPos : 0 < K := by dsimp only [K]; omega
  have hIdentity : (11 : ℕ) ^ e + K = 244 * a * z * (r + 1) := calc
    _ = (1 + 11 ^ e) + 122 * z * (2 * a + 1) := by dsimp only [K]; ring
    _ = 122 * z * (y + 1) + 244 * a * z := by rw [← hRaw]; ring
    _ = _ := by rw [hyA]; ring
  have hKDiv : (2 : ℕ) ^ 2576 ∣ 11 ^ e + K := by
    rw [hIdentity]
    exact hRDvd.mul_left _
  have hKSmall : K < 2 ^ 2440 := by
    by_cases hkThree : 3 ≤ k
    · have hjTwo := supplier_weight_two_of_idle_weight hkThree hYDvd hjWeight
      have haCap : 2 * a + 1 ≤ 242 * 2 ^ 1180 + 1 := calc
        _ = 242 * A + 1 := by
          dsimp only [a]
          rw [hjTwo, show (11 : ℕ) ^ (2 : ℕ) = 121 by decide]
          ring
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hACap) 1
      calc
        K ≤ 1 + 122 * 2 ^ 1237 * (242 * 2 ^ 1180 + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 122
            ((Nat.le_succ z).trans hSmallZ)) haCap) 1
        _ < _ := by decide +kernel
    have hZBound : 122 * z + 1 < 11 ^ (k + 344) := calc
      _ ≤ 122 * (z + 1) := by omega
      _ = (244 * D) * 11 ^ k := by rw [hz]; ring
      _ ≤ (244 * 2 ^ 1180) * 11 ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hDCap)
      _ < 11 ^ 344 * 11 ^ k := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (h11Pos _)
      _ = _ := by rw [← pow_add, Nat.add_comm 344 k]
    have hjSmall : j < k + 344 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
      ((Nat.le_of_dvd (Nat.succ_pos _) hZDvd).trans_lt hZBound)
    have hSumJK : j + k ≤ 347 := by omega
    have hZCap : z ≤ 2 * 11 ^ k * D := (Nat.le_succ z).trans_eq hz
    have hProductPos : 0 < (A * D) * 11 ^ (j + k) :=
      Nat.mul_pos (Nat.mul_pos hA hD) (h11Pos _)
    calc
      K ≤ 1 + 122 * (2 * 11 ^ k * D) * (3 * a) :=
        Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 122 hZCap) (by omega)) 1
      _ = 1 + 732 * ((A * D) * 11 ^ (j + k)) := by dsimp only [a]; rw [pow_add]; ring
      _ ≤ 733 * ((A * D) * 11 ^ (j + k)) := by omega
      _ = (733 * (A * D)) * 11 ^ (j + k) := by ring
      _ ≤ (733 * 2 ^ 1180) * 11 ^ 347 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hCap)
        (Nat.pow_le_pow_right (by decide) hSumJK)
      _ < _ := by decide +kernel
  exact not_dvd_add_of_positive_correction_in_gap hKPos hKSmall hGap hKDiv

/-- The certified upper gap excludes an idle successor in the small range
when the supplied nonseed has binary weight at least 2576. -/
theorem nine_binary_7522_idle_small_impossible {e y z r A D j k : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hCap : A * D ≤ 2 ^ 1180)
    (heHi : e ≤ 379078) (he4 : e % 4 = 2)
    (hExpBudget : j + k ≤ e) (hjWeight : j = padicValNat 11 (y + 1))
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (hRDvd : (2 : ℕ) ^ 2576 ∣ r + 1) (hSmallZ : z + 1 ≤ 2 ^ 1237) : False :=
  idle_small_impossible_of_gap hA hD hCap hExpBudget hjWeight hRaw hy hz hRDvd hSmallZ
    (nine_binary_7522_idle_gap_2576 heHi he4)

#print axioms nine_binary_7522_idle_small_impossible

end OMA.Erdos1052Z11NineBinary7522IdleSmall
