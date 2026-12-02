import Erdos1052Z11NineTwoElevenChainGaps
import Erdos1052Z11NineElevenChainValuationCuts
import Erdos1052Z11NineThreeElevenHighCases
import Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoElevenChainPrefix

open OMA.Erdos1052Z11NineTwoElevenChainGaps
  (nine_two_eleven_chain_gap_512 nine_two_eleven_chain_gap_2743 nine_two_eleven_chain_gap_2483)
open OMA.Erdos1052Z11NineElevenChainValuationCuts (not_dvd_add_of_positive_correction_in_gap)
open private eleven_weight_dvd_complement_succ from Erdos1052Z11NineThreeElevenHighCases
open private terminal_eleven_divides_shifted_nonseed from Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 3500

private theorem chain_corrections {e y z r t A D F H j k l h alpha beta : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hAD : A * D ≤ 2 ^ 203) (hADF : A * D * F ≤ 2 ^ 203) (hjl : j + l ≤ e)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ alpha * 11 ^ l * F * t) (hT : t + 1 = 2 ^ beta * 11 ^ h * H) :
    ∃ K M : ℕ, 0 < K ∧ K < 11 ^ (j + k + 62) ∧ (11 : ℕ) ^ (j + l) ∣ K ∧
      (2 : ℕ) ^ alpha ∣ 11 ^ e + K ∧
      0 < M ∧ M < 2 ^ alpha * 11 ^ (j + k + l + 62) ∧
      (2 : ℕ) ^ (alpha + beta) ∣ 11 ^ e + M := by
  let a : ℕ := 11 ^ j * A
  let U : ℕ := 2 ^ alpha * 11 ^ l * F
  let V : ℕ := 2 ^ beta * 11 ^ h * H
  let K : ℕ := 1 + 122 * z * (2 * a + 1)
  let M : ℕ := 1 + 122 * z * (2 * a * (U + 1) + 1)
  have h11Pos (n : ℕ) : 0 < (11 : ℕ) ^ n := Nat.pow_pos (by decide)
  have h2Pos (n : ℕ) : 0 < (2 : ℕ) ^ n := Nat.pow_pos (by decide)
  have haPos : 0 < a := Nat.mul_pos (h11Pos j) hA
  have hUPos : 0 < U := Nat.mul_pos (Nat.mul_pos (h2Pos alpha) (h11Pos l)) hF
  have hyA : y + 1 = 2 * a * r := by rw [hy]; dsimp only [a]; ring
  have hUForm : r + 1 = U * t := hR
  have hVForm : t + 1 = V := hT
  have hKPos : 0 < K := by dsimp only [K]; omega
  have hMPos : 0 < M := by dsimp only [M]; omega
  have hKIdentity : (11 : ℕ) ^ e + K = 244 * a * z * (r + 1) := calc
    _ = (1 + 11 ^ e) + 122 * z * (2 * a + 1) := by dsimp only [K]; ring
    _ = 122 * z * (y + 1) + 244 * a * z := by rw [← hRaw]; ring
    _ = _ := by rw [hyA]; ring
  have hMIdentity : (11 : ℕ) ^ e + M = 244 * a * z * U * V := calc
    _ = 11 ^ e + K + 244 * a * z * U := by dsimp only [M, K]; ring
    _ = 244 * a * z * (r + 1) + 244 * a * z * U := by rw [hKIdentity]
    _ = 244 * a * z * U * (t + 1) := by rw [hUForm]; ring
    _ = _ := by rw [hVForm]
  have hKWeighted : (11 : ℕ) ^ (j + l) ∣ 11 ^ e + K := by
    refine ⟨244 * A * z * 2 ^ alpha * F * t, ?_⟩
    rw [hKIdentity, hR, pow_add (11 : ℕ) j l]
    dsimp only [a]
    ring
  have hKDiv : (11 : ℕ) ^ (j + l) ∣ K :=
    (Nat.dvd_add_iff_right (pow_dvd_pow 11 hjl)).mpr hKWeighted
  have hKBinary : (2 : ℕ) ^ alpha ∣ 11 ^ e + K := by
    refine ⟨244 * a * z * 11 ^ l * F * t, ?_⟩
    rw [hKIdentity, hR]
    ring
  have hMBinary : (2 : ℕ) ^ (alpha + beta) ∣ 11 ^ e + M := by
    refine ⟨244 * a * z * 11 ^ l * F * 11 ^ h * H, ?_⟩
    rw [hMIdentity, pow_add (2 : ℕ) alpha beta]
    dsimp only [U, V]
    ring
  have hzCap : z ≤ 2 * 11 ^ k * D := (Nat.le_succ z).trans_eq hz
  have hProductPos : 0 < A * D * 11 ^ (j + k) := Nat.mul_pos (Nat.mul_pos hA hD) (h11Pos _)
  have hKCap : K < 11 ^ (j + k + 62) := calc
    K ≤ 1 + 122 * (2 * 11 ^ k * D) * (3 * a) :=
      Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 122 hzCap) (by omega)) 1
    _ = 1 + 732 * (A * D * 11 ^ (j + k)) := by dsimp only [a]; rw [pow_add]; ring
    _ ≤ 733 * (A * D * 11 ^ (j + k)) := by omega
    _ = (733 * (A * D)) * 11 ^ (j + k) := by ring
    _ ≤ (733 * 2 ^ 203) * 11 ^ (j + k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hAD)
    _ < 11 ^ 62 * 11 ^ (j + k) := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (h11Pos _)
    _ = _ := by rw [← pow_add, Nat.add_comm 62 (j + k)]
  have haUPos : 0 < a * U := Nat.mul_pos haPos hUPos
  have hMCoeff : 2 * a * (U + 1) + 1 ≤ 5 * (a * U) := calc
    _ = 2 * (a * (U + 1)) + 1 := by ring
    _ ≤ 2 * (a * (2 * U)) + 1 := Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))) 1
    _ = 4 * (a * U) + 1 := by ring
    _ ≤ _ := by omega
  have hWeightPos : 0 < 2 ^ alpha * 11 ^ (j + k + l) := Nat.mul_pos (h2Pos _) (h11Pos _)
  have hTriplePos : 0 < (2 ^ alpha * 11 ^ (j + k + l)) * (A * D * F) :=
    Nat.mul_pos hWeightPos (Nat.mul_pos (Nat.mul_pos hA hD) hF)
  have hMCap : M < 2 ^ alpha * 11 ^ (j + k + l + 62) := calc
    M ≤ 1 + 122 * (2 * 11 ^ k * D) * (5 * (a * U)) :=
      Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 122 hzCap) hMCoeff) 1
    _ = 1 + 1220 * ((2 ^ alpha * 11 ^ (j + k + l)) * (A * D * F)) := by
      dsimp only [a, U]
      rw [pow_add (11 : ℕ) (j + k) l, pow_add (11 : ℕ) j k]
      ring
    _ ≤ 1221 * ((2 ^ alpha * 11 ^ (j + k + l)) * (A * D * F)) := by omega
    _ = (2 ^ alpha * 11 ^ (j + k + l)) * (1221 * (A * D * F)) := by ring
    _ ≤ (2 ^ alpha * 11 ^ (j + k + l)) * (1221 * 2 ^ 203) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hADF)
    _ < (2 ^ alpha * 11 ^ (j + k + l)) * 11 ^ 62 :=
      Nat.mul_lt_mul_of_pos_left (by decide +kernel) hWeightPos
    _ = _ := by rw [Nat.mul_assoc, ← pow_add]
  exact ⟨K, M, hKPos, hKCap, hKDiv, hKBinary, hMPos, hMCap, hMBinary⟩

private theorem supplier_weight_two_of_idle_weight {y j k : ℕ}
    (hk : 3 ≤ k) (hDiv : (11 : ℕ) ^ k ∣ 122 * y + 1)
    (hj : j = padicValNat 11 (y + 1)) : j = 2 := by
  have hCube : (11 : ℕ) ^ 3 ∣ 122 * y + 1 := (pow_dvd_pow 11 hk).trans hDiv
  have hEq : 122 * (y + 1) = (122 * y + 1) + 121 := by omega
  have hSquare : (11 : ℕ) ^ 2 ∣ 122 * (y + 1) := by
    rw [hEq]
    exact Nat.dvd_add ((pow_dvd_pow 11 (by decide : 2 ≤ 3)).trans hCube) (dvd_refl _)
  have hDvd : (11 : ℕ) ^ 2 ∣ y + 1 := by
    have h := Nat.dvd_sub hSquare (dvd_mul_right ((11 : ℕ) ^ 2) (y + 1))
    rwa [show 122 * (y + 1) - 11 ^ 2 * (y + 1) = y + 1 by omega] at h
  have hNot : ¬ (11 : ℕ) ^ 3 ∣ y + 1 := by
    intro h
    have hScaled := h.mul_left 122
    rw [hEq] at hScaled
    exact (by decide : ¬ (11 : ℕ) ^ 3 ∣ 121) ((Nat.dvd_add_iff_right hCube).mpr hScaled)
  have hIff {a : ℕ} : (11 : ℕ) ^ a ∣ y + 1 ↔ a ≤ j := by
    rw [hj]
    exact Nat.pow_dvd_iff_le_padicValNat (by decide) (Nat.succ_ne_zero y)
  have hLo := hIff.mp hDvd
  have hHi : ¬ 3 ≤ j := fun h => hNot (hIff.mpr h)
  omega

/-- The three upper gaps orient the eleven source and bound the weights in
its two-step successor chain. -/
theorem two_eleven_chain_prefix_of_gaps {e y z r t A D F H j k l h alpha beta : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F) (hH : 0 < H) (hrPos : 0 < r)
    (hCap : A * D * F * H ≤ 2 ^ 203) (hExpBudget : j + k + l + h ≤ e)
    (hjWeight : j = padicValNat 11 (y + 1)) (hWeight : 2743 ≤ alpha + beta)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ alpha * 11 ^ l * F * t) (hT : t + 1 = 2 ^ beta * 11 ^ h * H)
    (hGap512 : (11 : ℕ) ^ e % 2 ^ 512 + 11 ^ 138 < 2 ^ 512)
    (hGap2743 : (11 : ℕ) ^ e % 2 ^ 2743 + 2 ^ 511 * 11 ^ 275 < 2 ^ 2743)
    (hGap2483 : (11 : ℕ) ^ e % 2 ^ 2483 + 11 ^ 704 < 2 ^ 2483) :
    75 ≤ k ∧ j = 2 ∧ l ≤ 61 ∧ (11 : ℕ) ^ (k - 2) ∣ 244 * A * r - 1 ∧
      (t + 1 ≤ 2 ^ 260 → 2483 ≤ alpha ∧ 641 ≤ k) := by
  have hADF : A * D * F ≤ 2 ^ 203 := (Nat.le_mul_of_pos_right _ hH).trans hCap
  have hAD : A * D ≤ 2 ^ 203 := (Nat.le_mul_of_pos_right _ hF).trans hADF
  have hACap : A ≤ 2 ^ 203 := (Nat.le_mul_of_pos_right _ hD).trans hAD
  have hDCap : D ≤ 2 ^ 203 := (Nat.le_mul_of_pos_left _ hA).trans hAD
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
  obtain ⟨K, M, hKPos, hKCap, hKDiv, hKBinary, hMPos, hMCap, hMBinary⟩ :=
    chain_corrections hA hD hF hAD hADF (by omega) hRaw hy hz hR hT
  have hJLK : j + l < j + k + 62 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
      ((Nat.le_of_dvd hKPos hKDiv).trans_lt hKCap)
  have hkLo : 75 ≤ k := by
    by_contra! hkSmall
    have hSumJK : j + k ≤ 76 := by
      by_cases hkThree : 3 ≤ k
      · have hjTwo := supplier_weight_two_of_idle_weight hkThree hYDvd hjWeight
        omega
      have hZBound : 122 * z + 1 < 11 ^ (k + 62) := calc
        _ ≤ 122 * (z + 1) := by omega
        _ = (244 * D) * 11 ^ k := by rw [hz]; ring
        _ ≤ (244 * 2 ^ 203) * 11 ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hDCap)
        _ < 11 ^ 62 * 11 ^ k := Nat.mul_lt_mul_of_pos_right (by decide +kernel)
          (Nat.pow_pos (by decide))
        _ = _ := by rw [← pow_add, Nat.add_comm 62 k]
      have hjSmall : j < k + 62 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
        ((Nat.le_of_dvd (Nat.succ_pos _) hZDvd).trans_lt hZBound)
      omega
    have halpha : alpha ≤ 511 := by
      by_contra! hHigh
      have hDiv : (2 : ℕ) ^ 512 ∣ 11 ^ e + K :=
        (pow_dvd_pow 2 (show 512 ≤ alpha by omega)).trans hKBinary
      have hSmall : K < 11 ^ 138 := hKCap.trans_le
        (Nat.pow_le_pow_right (by decide) (show j + k + 62 ≤ 138 by omega))
      exact not_dvd_add_of_positive_correction_in_gap hKPos hSmall hGap512 hDiv
    have hSmall : M < 2 ^ 511 * 11 ^ 275 := hMCap.trans_le (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) halpha)
      (Nat.pow_le_pow_right (by decide) (show j + k + l + 62 ≤ 275 by omega)))
    exact not_dvd_add_of_positive_correction_in_gap hMPos hSmall hGap2743
      ((pow_dvd_pow 2 hWeight).trans hMBinary)
  have hjTwo : j = 2 := supplier_weight_two_of_idle_weight (by omega) hYDvd hjWeight
  have hy' : y + 1 = 242 * A * r := by
    rw [hy, hjTwo, show (2 : ℕ) * 11 ^ (2 : ℕ) = 242 by decide +kernel]
  have hDvd := terminal_eleven_divides_shifted_nonseed hA hrPos (show 2 ≤ k by omega) hkExp hRaw hy' hz
  have hlHi : l ≤ 61 := by
    by_contra! hLarge
    have hDiv : (11 : ℕ) ^ 62 ∣ 244 * A * r - 1 :=
      (pow_dvd_pow 11 (show 62 ≤ k - 2 by omega)).trans hDvd
    have hSum : (11 : ℕ) ^ 62 ∣ 244 * A * (r + 1) := by
      have hRDiv : (11 : ℕ) ^ 62 ∣ r + 1 := by
        rw [hR]
        exact (((pow_dvd_pow 11 (show 62 ≤ l by omega)).mul_left _).mul_right _).mul_right _
      exact hRDiv.mul_left _
    have hEq : 244 * A * (r + 1) = (244 * A * r - 1) + (244 * A + 1) := by
      have hrOne : 1 ≤ 244 * A * r := Nat.mul_pos (Nat.mul_pos (by decide) hA) hrPos
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hEq] at hSum
    have hdDiv := (Nat.dvd_add_iff_right hDiv).mpr hSum
    have hdBound : 244 * A + 1 < 11 ^ 62 :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left 244 hACap) 1).trans_lt (by decide +kernel)
    exact hdBound.not_ge (Nat.le_of_dvd (Nat.succ_pos _) hdDiv)
  refine ⟨hkLo, hjTwo, hlHi, hDvd, ?_⟩
  intro hSmall
  have hBetaPow : (2 : ℕ) ^ beta ≤ t + 1 := calc
    _ ≤ (2 ^ beta * 11 ^ h) * H :=
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < (11 : ℕ)))).trans
        (Nat.le_mul_of_pos_right _ hH)
    _ = _ := hT.symm
  have hBeta : beta ≤ 260 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (hBetaPow.trans hSmall)
  have hAlpha : 2483 ≤ alpha := by omega
  refine ⟨hAlpha, ?_⟩
  by_contra! hkSmall
  have hKSmall : K < 11 ^ 704 := hKCap.trans_le
    (Nat.pow_le_pow_right (by decide) (show j + k + 62 ≤ 704 by omega))
  exact not_dvd_add_of_positive_correction_in_gap hKPos hKSmall hGap2483
    ((pow_dvd_pow 2 hAlpha).trans hKBinary)

/-- The checked gaps cover the full eleven exponent window. -/
theorem two_eleven_chain_prefix {e y z r t A D F H j k l h alpha beta : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F) (hH : 0 < H) (hrPos : 0 < r)
    (hCap : A * D * F * H ≤ 2 ^ 203) (heHi : e ≤ 379078) (he4 : e % 4 = 2)
    (hExpBudget : j + k + l + h ≤ e) (hjWeight : j = padicValNat 11 (y + 1))
    (hWeight : 2743 ≤ alpha + beta) (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ alpha * 11 ^ l * F * t) (hT : t + 1 = 2 ^ beta * 11 ^ h * H) :
    75 ≤ k ∧ j = 2 ∧ l ≤ 61 ∧ (11 : ℕ) ^ (k - 2) ∣ 244 * A * r - 1 ∧
      (t + 1 ≤ 2 ^ 260 → 2483 ≤ alpha ∧ 641 ≤ k) :=
  two_eleven_chain_prefix_of_gaps hA hD hF hH hrPos hCap hExpBudget hjWeight hWeight hRaw hy hz hR hT
    (nine_two_eleven_chain_gap_512 heHi he4) (nine_two_eleven_chain_gap_2743 heHi he4)
    (nine_two_eleven_chain_gap_2483 heHi he4)

#print axioms two_eleven_chain_prefix_of_gaps
#print axioms two_eleven_chain_prefix

end OMA.Erdos1052Z11NineTwoElevenChainPrefix
