import Erdos1052Z11NineSophieSingletonArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieSingletonChainArithmetic

open OMA.Erdos1052Z11NineElevenChainValuationCuts (not_dvd_add_of_positive_correction_in_gap)
open private singleton_correction_cut from Erdos1052Z11NineSophieSingletonArithmetic

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 20000

private theorem first_binary_gap : 1 + (10 : ℕ) ^ 513 < 2 ^ 1711 := by
  decide +kernel

private theorem second_correction_cut :
    5 * (1 + 2 * 11 ^ 3 * (10 : ℕ) ^ 508 + 2 * 11 ^ 501 * 10 ^ 508 * 2 ^ 1710) < 10 ^ 1547 := by
  decide +kernel

private theorem second_binary_gap : 1 + (10 : ℕ) ^ 1547 < 2 ^ 5140 := by
  decide +kernel

private theorem chain_size_cut :
    10 * (10 : ℕ) ^ 508 * 11 ^ 2000 * 2 ^ (1710 + 5139) < 2 ^ 15459 := by
  decide +kernel

private theorem singleton_chain_correction_and_size {R c p t v b d j k l D F J : ℕ}
    (hR : R = c * p) (hc : c = 1 ∨ c = 5)
    (hj : j ≤ 3) (hD : 0 < D) (hF : 0 < F) (hJ : 0 < J)
    (hCap : D * F * J ≤ 10 ^ 508)
    (hP : p + 1 = 2 * 11 ^ j * D * t) (hT : t + 1 = 2 ^ b * 11 ^ k * F * v)
    (hV : v + 1 = 2 ^ d * 11 ^ l * J)
    (hElevenLow : R % 11 ^ 499 + 10 ^ 513 < 11 ^ 499) (hBinaryLow : R % 2 ^ 1711 = 1)
    (hGap : R % 11 ^ 1500 + 10 ^ 1547 < 11 ^ 1500) :
    b ≤ 1710 ∧ R ≤ 10 * (D * F * J) * 11 ^ 2000 * 2 ^ (b + d) ∧
      ∃ K : ℕ, 0 < K ∧ K < 10 ^ 1547 ∧ 2 ^ d ∣ R + K := by
  let U : ℕ := 2 * 11 ^ j * D
  let V : ℕ := 2 ^ b * 11 ^ k * F
  let W : ℕ := 2 ^ d * 11 ^ l * J
  let K₁ : ℕ := c * (1 + U)
  let K₂ : ℕ := c * (1 + U + U * V)
  change p + 1 = U * t at hP
  change t + 1 = V * v at hT
  change v + 1 = W at hV
  have hC : 0 < c ∧ c ≤ 5 := by rcases hc with rfl | rfl <;> decide
  have hDF : D * F ≤ 10 ^ 508 := (Nat.le_mul_of_pos_right _ hJ).trans hCap
  have hDLe : D ≤ 10 ^ 508 := (Nat.le_mul_of_pos_right _ hF).trans hDF
  have hULe : U ≤ 2 * 11 ^ 3 * 10 ^ 508 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hj)) hDLe
  have hUPos : 0 < U := Nat.mul_pos (by positivity : 0 < 2 * 11 ^ j) hD
  have hK₁Pos : 0 < K₁ := Nat.mul_pos hC.1 (hUPos.trans_le (Nat.le_add_left _ _))
  have hK₁Size : K₁ < 10 ^ 513 := calc
    _ ≤ 5 * (1 + 2 * 11 ^ 3 * 10 ^ 508) := Nat.mul_le_mul hC.2 (Nat.add_le_add_left hULe 1)
    _ < _ := singleton_correction_cut
  have hFirst : R + K₁ = c * U * V * v := calc
    _ = c * (p + 1) + c * U := by rw [hR]; dsimp only [K₁]; ring
    _ = c * U * (t + 1) := by rw [hP]; ring
    _ = _ := by rw [hT]; ring
  have hFirstDvd {z : ℕ} (hz : z ∣ V) : z ∣ R + K₁ := by
    rw [hFirst]
    exact (hz.mul_left (c * U)).mul_right v
  have hk : k ≤ 498 := by
    by_contra hHigh
    have hDiv : (11 : ℕ) ^ k ∣ V := ⟨2 ^ b * F, by dsimp only [V]; ac_rfl⟩
    exact not_dvd_add_of_positive_correction_in_gap hK₁Pos hK₁Size hElevenLow
      (hFirstDvd ((pow_dvd_pow 11 (show 499 ≤ k by omega)).trans hDiv))
  have hb : b ≤ 1710 := by
    by_contra hHigh
    have hDiv : (2 : ℕ) ^ b ∣ V := ⟨11 ^ k * F, by dsimp only [V]; ac_rfl⟩
    have hClear : R % 2 ^ 1711 + 10 ^ 513 < 2 ^ 1711 := hBinaryLow.symm ▸ first_binary_gap
    exact not_dvd_add_of_positive_correction_in_gap hK₁Pos hK₁Size hClear
      (hFirstDvd ((pow_dvd_pow 2 (show 1711 ≤ b by omega)).trans hDiv))
  have hUVLe : U * V ≤ 2 * 11 ^ 501 * 10 ^ 508 * 2 ^ 1710 := calc
    _ = 2 * 11 ^ (j + k) * (D * F) * 2 ^ b := by dsimp only [U, V]; rw [pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))) hDF)
      (Nat.pow_le_pow_right Nat.zero_lt_two hb)
  have hK₂Pos : 0 < K₂ := Nat.mul_pos hC.1 (by omega)
  have hK₂Size : K₂ < 10 ^ 1547 := calc
    _ ≤ 5 * (1 + 2 * 11 ^ 3 * 10 ^ 508 + 2 * 11 ^ 501 * 10 ^ 508 * 2 ^ 1710) :=
      Nat.mul_le_mul hC.2 (Nat.add_le_add (Nat.add_le_add_left hULe 1) hUVLe)
    _ < _ := second_correction_cut
  have hSecond : R + K₂ = c * U * V * (v + 1) := calc
    _ = (R + K₁) + c * U * V := by dsimp only [K₁, K₂]; ring
    _ = _ := by rw [hFirst]; ring
  have hSecondDvd {z : ℕ} (hz : z ∣ W) : z ∣ R + K₂ := by
    rw [hSecond, hV]
    exact hz.mul_left (c * U * V)
  have hl : l ≤ 1499 := by
    by_contra hHigh
    have hDiv : (11 : ℕ) ^ l ∣ W := ⟨2 ^ d * J, by dsimp only [W]; ac_rfl⟩
    exact not_dvd_add_of_positive_correction_in_gap hK₂Pos hK₂Size hGap
      (hSecondDvd ((pow_dvd_pow 11 (show 1500 ≤ l by omega)).trans hDiv))
  have hMass : R ≤ 10 * (D * F * J) * 11 ^ 2000 * 2 ^ (b + d) := calc
    _ ≤ R + K₂ := Nat.le_add_right _ _
    _ = c * U * V * W := hSecond.trans (congrArg (c * U * V * ·) hV)
    _ = (c * 2) * (D * F * J) * 11 ^ (j + k + l) * 2 ^ (b + d) := by
      dsimp only [U, V, W]
      simp only [pow_add]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 hC.2))
      (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (by omega)))
  have hDiv : (2 : ℕ) ^ d ∣ W := ⟨11 ^ l * J, by dsimp only [W]; ac_rfl⟩
  exact ⟨hb, hMass, K₂, hK₂Pos, hK₂Size, hSecondDvd hDiv⟩

/-- The singleton block retains the joint cofactor product and the two binary weights. -/
theorem sophie_singleton_chain_size {u R c p t v b d j k l D F J : ℕ}
    (_hu : 9823 ≤ u) (hR : R = c * p) (hc : c = 1 ∨ c = 5) (_hSize : 2 ^ (u - 1) ≤ R)
    (hj : j ≤ 3) (hD : 0 < D) (hF : 0 < F) (hJ : 0 < J) (_hv : 0 < v)
    (hCap : D * F * J ≤ 10 ^ 508)
    (hP : p + 1 = 2 * 11 ^ j * D * t) (hT : t + 1 = 2 ^ b * 11 ^ k * F * v)
    (hV : v + 1 = 2 ^ d * 11 ^ l * J)
    (hElevenLow : R % 11 ^ 499 + 10 ^ 513 < 11 ^ 499) (hBinaryLow : R % 2 ^ 1711 = 1)
    (hGap : R % 11 ^ 1500 + 10 ^ 1547 < 11 ^ 1500) :
    R ≤ 10 * (D * F * J) * 11 ^ 2000 * 2 ^ (b + d) :=
  (singleton_chain_correction_and_size hR hc hj hD hF hJ hCap hP hT hV hElevenLow hBinaryLow hGap).2.1

/-- The two successive corrections in a supplied singleton bound its binary
half-index when the raw block has both eleven-adic residue gaps. -/
theorem sophie_singleton_chain_half_index_le_15459 {u R c p t v b d j k l D F J : ℕ}
    (hu : 9823 ≤ u) (hR : R = c * p) (hc : c = 1 ∨ c = 5) (hSize : 2 ^ (u - 1) ≤ R)
    (hj : j ≤ 3) (hD : 0 < D) (hF : 0 < F) (hJ : 0 < J) (_hv : 0 < v)
    (hCap : D * F * J ≤ 10 ^ 508)
    (hP : p + 1 = 2 * 11 ^ j * D * t) (hT : t + 1 = 2 ^ b * 11 ^ k * F * v)
    (hV : v + 1 = 2 ^ d * 11 ^ l * J)
    (hElevenLow : R % 11 ^ 499 + 10 ^ 513 < 11 ^ 499) (hBinaryLow : R % 2 ^ 1711 = 1)
    (hGap : R % 11 ^ 1500 + 10 ^ 1547 < 11 ^ 1500) (hBinaryHigh : R % 2 ^ 5140 = 1) :
    u ≤ 15459 := by
  obtain ⟨hb, hMass, K, hKPos, hKSize, hKDiv⟩ :=
    singleton_chain_correction_and_size hR hc hj hD hF hJ hCap hP hT hV hElevenLow hBinaryLow hGap
  have hd : d ≤ 5139 := by
    by_contra hHigh
    have hClear : R % 2 ^ 5140 + 10 ^ 1547 < 2 ^ 5140 := hBinaryHigh.symm ▸ second_binary_gap
    exact not_dvd_add_of_positive_correction_in_gap hKPos hKSize hClear
      ((pow_dvd_pow 2 (show 5140 ≤ d by omega)).trans hKDiv)
  have hPower : (2 : ℕ) ^ (u - 1) < 2 ^ 15459 := calc
    _ ≤ R := hSize
    _ ≤ 10 * (D * F * J) * 11 ^ 2000 * 2 ^ (b + d) := hMass
    _ ≤ 10 * (10 : ℕ) ^ 508 * 11 ^ 2000 * 2 ^ (1710 + 5139) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCap))
        (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.add_le_add hb hd))
    _ < _ := chain_size_cut
  have hPred := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hPower
  calc
    u = u - 1 + 1 := (Nat.sub_add_cancel ((by decide : 1 ≤ 9823).trans hu)).symm
    _ ≤ 15459 := Nat.succ_le_of_lt hPred

#print axioms sophie_singleton_chain_size
#print axioms sophie_singleton_chain_half_index_le_15459

end OMA.Erdos1052Z11NineSophieSingletonChainArithmetic
