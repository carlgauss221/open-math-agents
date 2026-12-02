import Erdos1052Z11NineTwoElevenChainPrefix

namespace OMA.Erdos1052Z11NineDistinctElevenSmallPrefix

open OMA.Erdos1052Z11NineTwoElevenChainGaps (nine_two_eleven_chain_gap_2483)
open OMA.Erdos1052Z11NineElevenChainValuationCuts (not_dvd_add_of_positive_correction_in_gap)
open private supplier_weight_two_of_idle_weight from Erdos1052Z11NineTwoElevenChainPrefix
open private eleven_weight_dvd_complement_succ from Erdos1052Z11NineThreeElevenHighCases
open private terminal_eleven_divides_shifted_nonseed from Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 3100

/-- A small second child and a large binary weight at the first child
force the second supplier's eleven weight above the low range. -/
theorem nine_distinct_eleven_small_prefix {e y z r t A D j k : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hrPos : 0 < r) (htPos : 0 < t)
    (hCap : A * D ≤ 2 ^ 203) (heHi : e ≤ 379078) (he4 : e % 4 = 2)
    (hExpBudget : j + k ≤ e) (hjWeight : j = padicValNat 11 (y + 1))
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D * t)
    (hRDvd : (2 : ℕ) ^ 2483 ∣ r + 1) (hSmallT : t + 1 ≤ 2 ^ 260) :
    566 ≤ k ∧ j = 2 ∧ (11 : ℕ) ^ (k - 2) ∣ 244 * A * r - 1 := by
  have hTCut : t ≤ 2 ^ 260 := (Nat.le_succ t).trans hSmallT
  have hADt : A * D * t ≤ 2 ^ 463 := calc
    _ ≤ (2 : ℕ) ^ 203 * 2 ^ 260 := Nat.mul_le_mul hCap hTCut
    _ = _ := by decide +kernel
  have hDt : D * t ≤ 2 ^ 463 := (Nat.le_mul_of_pos_left _ hA).trans
    (by simpa only [Nat.mul_assoc] using hADt)
  have hjExp : j ≤ e := by omega
  have hkExp : k ≤ e := by omega
  have hYDiv : (11 : ℕ) ^ j ∣ y + 1 := by
    rw [hy]
    exact (((dvd_refl _).mul_left 2).mul_right A).mul_right r
  have hZDiv : (11 : ℕ) ^ k ∣ z + 1 := by
    rw [hz]
    exact (((dvd_refl _).mul_left 2).mul_right D).mul_right t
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
  have hKDiv : (2 : ℕ) ^ 2483 ∣ 11 ^ e + K := by
    rw [hIdentity]
    exact hRDvd.mul_left _
  have hZCap : z ≤ 2 * 11 ^ k * D * t := (Nat.le_succ z).trans_eq hz
  have hProductPos : 0 < (A * D * t) * 11 ^ (j + k) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA hD) htPos) (h11Pos _)
  have hKCap : K < 11 ^ (j + k + 137) := calc
    K ≤ 1 + 122 * (2 * 11 ^ k * D * t) * (3 * a) :=
      Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 122 hZCap) (by omega)) 1
    _ = 1 + 732 * ((A * D * t) * 11 ^ (j + k)) := by dsimp only [a]; rw [pow_add]; ring
    _ ≤ 733 * ((A * D * t) * 11 ^ (j + k)) := by omega
    _ = (733 * (A * D * t)) * 11 ^ (j + k) := by ring
    _ ≤ (733 * 2 ^ 463) * 11 ^ (j + k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hADt)
    _ < 11 ^ 137 * 11 ^ (j + k) := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (h11Pos _)
    _ = _ := by rw [← pow_add, Nat.add_comm 137 (j + k)]
  have hkLo : 566 ≤ k := by
    by_contra! hkSmall
    have hSumJK : j + k ≤ 567 := by
      by_cases hkThree : 3 ≤ k
      · have hjTwo := supplier_weight_two_of_idle_weight hkThree hYDvd hjWeight
        omega
      have hZBound : 122 * z + 1 < 11 ^ (k + 137) := calc
        _ ≤ 122 * (z + 1) := by omega
        _ = (244 * (D * t)) * 11 ^ k := by rw [hz]; ring
        _ ≤ (244 * 2 ^ 463) * 11 ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hDt)
        _ < 11 ^ 137 * 11 ^ k := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (h11Pos _)
        _ = _ := by rw [← pow_add, Nat.add_comm 137 k]
      have hjSmall : j < k + 137 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
        ((Nat.le_of_dvd (Nat.succ_pos _) hZDvd).trans_lt hZBound)
      have hLowSum : j + k ≤ 140 := by omega
      exact hLowSum.trans (by decide)
    have hKSmall : K < 11 ^ 704 := hKCap.trans_le
      (Nat.pow_le_pow_right (by decide) (show j + k + 137 ≤ 704 by omega))
    exact not_dvd_add_of_positive_correction_in_gap hKPos hKSmall
      (nine_two_eleven_chain_gap_2483 heHi he4) hKDiv
  have hjTwo : j = 2 := supplier_weight_two_of_idle_weight (by omega) hYDvd hjWeight
  have hy' : y + 1 = 242 * A * r := by
    rw [hy, hjTwo, show (2 : ℕ) * 11 ^ (2 : ℕ) = 242 by decide +kernel]
  have hz' : z + 1 = 2 * 11 ^ k * (D * t) := by simpa only [Nat.mul_assoc] using hz
  exact ⟨hkLo, hjTwo,
    terminal_eleven_divides_shifted_nonseed hA hrPos (show 2 ≤ k by omega) hkExp hRaw hy' hz'⟩

#print axioms nine_distinct_eleven_small_prefix

end OMA.Erdos1052Z11NineDistinctElevenSmallPrefix
