import Erdos1052Z11NineElevenSideLargeFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeElevenSuccessorsLarge

open private scanPage scan_pages ones45 upper_gap_of_ones45_eq_zero
  from Erdos1052Z11NineElevenSideLargeFactors

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 10000

private theorem extended_scan_pages :
    (List.range 9).all (fun page => scanPage (16 + page)) = true := by
  decide +kernel

private theorem pow_eleven_ones45_eq_zero_extended {d : ℕ} (hd : d ≤ 2410) :
    ones45 ((11 : ℕ) ^ d) = 0 := by
  have hPage : scanPage (d / 100) = true := by
    by_cases hEarly : d / 100 < 16
    · exact List.all_eq_true.mp scan_pages _ (List.mem_range.mpr hEarly)
    · have hChecked := List.all_eq_true.mp extended_scan_pages (d / 100 - 16)
        (List.mem_range.mpr (by omega))
      rwa [Nat.add_sub_of_le (show 16 ≤ d / 100 by omega)] at hChecked
  have hIndex := List.all_eq_true.mp hPage (d % 100)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change decide (ones45 ((11 : ℕ) ^ (100 * (d / 100) + d % 100)) = 0) = true at hIndex
  rw [Nat.div_add_mod] at hIndex
  exact of_decide_eq_true hIndex

private theorem three_factor_telescoping {y z r L : ℕ}
    (hy : L ≤ y + 1) (hz : L ≤ z + 1) (hr : L ≤ r + 1) :
    ∃ Δ : ℕ, (y + 1) * (z + 1) * (r + 1) = y * z * r + Δ ∧
      L * Δ ≤ 3 * ((y + 1) * (z + 1) * (r + 1)) := by
  let S := (y + 1) * (z + 1) * (r + 1)
  let Δ := (z + 1) * (r + 1) + y * (r + 1) + y * z
  refine ⟨Δ, by dsimp only [Δ]; ring, ?_⟩
  change L * Δ ≤ 3 * S
  have h₁ : L * ((z + 1) * (r + 1)) ≤ S := calc
    _ = L * (z + 1) * (r + 1) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hy)
  have h₂ : L * (y * (r + 1)) ≤ S := calc
    _ = y * L * (r + 1) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) hz)
  have h₃ : L * (y * z) ≤ S := calc
    _ = y * z * L := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) hr
  calc
    _ = L * ((z + 1) * (r + 1)) + L * (y * (r + 1)) + L * (y * z) := by
      dsimp only [Δ]; ring
    _ ≤ S + S + S := Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃
    _ = _ := by ring

/-- The coefficient bound forces a run of forty-five ones in the binary
expansion of a power of eleven. The exponent bound places it in the scan. -/
theorem three_eleven_successors_large_impossible {y z r e w J P L cap wMax δMax : ℕ}
    (hy : (2 : ℕ) ^ (L + 1) ≤ y + 1) (hz : (2 : ℕ) ^ (L + 1) ≤ z + 1)
    (hr : (2 : ℕ) ^ (L + 1) ≤ r + 1)
    (hSuccProd : (y + 1) * (z + 1) * (r + 1) = r * (4 * 2 ^ w * 11 ^ J * P))
    (hwLo : 46 ≤ w) (hwHi : w ≤ wMax) (hjle : J ≤ e) (hCap : P ≤ 2 ^ cap)
    (hCoeffBound : 1464 * (2 : ℕ) ^ (45 + cap) < 2 ^ L)
    (hExponentBound : 488 * (2 : ℕ) ^ (wMax + cap) < 11 ^ (δMax + 1))
    (hδCap : δMax ≤ 2410)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e) : False := by
  let N := (11 : ℕ) ^ J
  let T := (2 : ℕ) ^ w
  let Q := 488 * T * N * P
  have hNPos : 0 < N := Nat.pow_pos (by decide)
  have hTPos : 0 < T := Nat.pow_pos Nat.zero_lt_two
  have hTwo : 2 ≤ (2 : ℕ) ^ (L + 1) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (show 1 ≤ L + 1 by omega)
  have hrPos : 0 < r := by omega
  obtain ⟨Δ, hTel, hDiff⟩ := three_factor_telescoping hy hz hr
  have hRawProd : r * Q = r * (1 + 11 ^ e) + 122 * Δ := calc
    _ = 122 * ((y + 1) * (z + 1) * (r + 1)) := by
      rw [hSuccProd]
      dsimp only [Q, T, N]
      ring
    _ = r * (122 * (y * z)) + 122 * Δ := by rw [hTel]; ring
    _ = _ := by rw [hRaw]
  have hQLo : 1 + 11 ^ e ≤ Q := by
    apply Nat.le_of_mul_le_mul_left (c := r) _ hrPos
    rw [hRawProd]
    exact Nat.le_add_right _ _
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le (show 11 ^ e ≤ Q by omega)
  have hDPos : 0 < D := by omega
  have hDvdQ : N ∣ Q := ⟨488 * T * P, by dsimp only [Q]; ac_rfl⟩
  have hDvdE : N ∣ 11 ^ e := pow_dvd_pow 11 hjle
  have hDvdD : N ∣ D := (Nat.dvd_add_iff_right hDvdE).mpr (hD ▸ hDvdQ)
  obtain ⟨d, hd⟩ := hDvdD
  have hdPos : 0 < d := by
    by_contra! hZero
    have hdZero : d = 0 := by omega
    rw [hdZero, mul_zero] at hd
    omega
  let δ := e - J
  have hE : (11 : ℕ) ^ e = N * 11 ^ δ := by
    dsimp only [N, δ]
    rw [← pow_add, Nat.add_sub_of_le hjle]
  have hFinal : 488 * T * P = 11 ^ δ + d := by
    apply Nat.eq_of_mul_eq_mul_left hNPos
    calc
      _ = Q := by dsimp only [Q]; ac_rfl
      _ = 11 ^ e + D := hD
      _ = _ := by rw [hE, hd, Nat.mul_add]
  have hDeltaEq : r * D = r + 122 * Δ := by
    rw [hD] at hRawProd
    simp only [Nat.mul_add, Nat.mul_one] at hRawProd
    omega
  have hDLe : (2 : ℕ) ^ (L + 1) * D ≤ 2 ^ (L + 1) + 1464 * T * N * P := by
    apply Nat.le_of_mul_le_mul_left (c := r) _ hrPos
    calc
      _ = 2 ^ (L + 1) * (r * D) := Nat.mul_left_comm _ _ _
      _ = 2 ^ (L + 1) * r + 122 * (2 ^ (L + 1) * Δ) := by rw [hDeltaEq]; ring
      _ ≤ 2 ^ (L + 1) * r + 122 * (3 * ((y + 1) * (z + 1) * (r + 1))) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hDiff) _
      _ = _ := by rw [hSuccProd]; dsimp only [T, N]; ring
  have hTNLarge : (2 : ℕ) ^ 46 ≤ T * N :=
    (Nat.pow_le_pow_right Nat.zero_lt_two hwLo).trans
      (Nat.le_mul_of_pos_right T hNPos)
  have hConstant : (2 : ℕ) ^ 45 * 2 ^ (L + 1) ≤ 2 ^ L * (T * N) := calc
    _ = 2 ^ L * 2 ^ 46 := by rw [← pow_add, ← pow_add, show 45 + (L + 1) = L + 46 by omega]
    _ ≤ _ := Nat.mul_le_mul_left _ hTNLarge
  have hCoefficient : 1464 * (2 : ℕ) ^ 45 * P < 2 ^ L := calc
    _ ≤ 1464 * 2 ^ 45 * 2 ^ cap := Nat.mul_le_mul_left _ hCap
    _ = 1464 * 2 ^ (45 + cap) := by rw [pow_add, Nat.mul_assoc]
    _ < _ := hCoeffBound
  have hdScaled : (2 : ℕ) ^ (L + 1) * (N * (2 ^ 45 * d)) < 2 ^ (L + 1) * (N * T) := calc
    _ = 2 ^ 45 * (2 ^ (L + 1) * D) := by rw [hd]; ac_rfl
    _ ≤ 2 ^ 45 * (2 ^ (L + 1) + 1464 * T * N * P) := Nat.mul_le_mul_left _ hDLe
    _ = 2 ^ 45 * 2 ^ (L + 1) + (1464 * 2 ^ 45 * P) * (T * N) := by ring
    _ < 2 ^ L * (T * N) + 2 ^ L * (T * N) :=
      Nat.add_lt_add_of_le_of_lt hConstant
        (Nat.mul_lt_mul_of_pos_right hCoefficient (Nat.mul_pos hTPos hNPos))
    _ = _ := by rw [pow_succ]; ring
  have hdTight : (2 : ℕ) ^ 45 * d < T :=
    Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left hdScaled)
  have hδPower : (11 : ℕ) ^ δ < 11 ^ (δMax + 1) := calc
    _ < 488 * T * P := hFinal ▸ Nat.lt_add_of_pos_right hdPos
    _ ≤ 488 * T * 2 ^ cap := Nat.mul_le_mul_left _ hCap
    _ = 488 * 2 ^ (w + cap) := by dsimp only [T]; rw [pow_add, Nat.mul_assoc]
    _ ≤ 488 * 2 ^ (wMax + cap) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.add_le_add_right hwHi cap))
    _ < _ := hExponentBound
  have hδ : δ ≤ δMax := by
    by_contra! hAbove
    exact hδPower.not_ge (Nat.pow_le_pow_right (by decide) hAbove)
  have hGap := upper_gap_of_ones45_eq_zero
    (pow_eleven_ones45_eq_zero_extended (hδ.trans hδCap)) (show 45 ≤ w by omega)
  have hdWindow : d < (2 : ℕ) ^ (w - 45) := by
    apply Nat.lt_of_mul_lt_mul_left (a := (2 : ℕ) ^ 45)
    rw [← pow_add, Nat.add_sub_of_le (show 45 ≤ w by omega)]
    exact hdTight
  have hResidueLt : (11 : ℕ) ^ δ % 2 ^ w + d < 2 ^ w :=
    (Nat.add_le_add_left hdWindow.le _).trans_lt hGap
  have hdLt : d < (2 : ℕ) ^ w := (Nat.le_add_left _ _).trans_lt hResidueLt
  have hDiv : T ∣ (11 : ℕ) ^ δ + d := hFinal ▸
    ((dvd_refl T).mul_left 488).mul_right P
  have hRem := Nat.mod_eq_zero_of_dvd hDiv
  change ((11 : ℕ) ^ δ + d) % 2 ^ w = 0 at hRem
  rw [Nat.add_mod, Nat.mod_eq_of_lt hdLt, Nat.mod_eq_of_lt hResidueLt] at hRem
  omega

/-- Three large eleven-side successors in the binary case at exponent 7522
are impossible. -/
theorem nine_three_eleven_successors_large_impossible {y z r e w J P : ℕ}
    (hy : (2 : ℕ) ^ 1237 ≤ y + 1) (hz : (2 : ℕ) ^ 1237 ≤ z + 1)
    (hr : (2 : ℕ) ^ 1237 ≤ r + 1)
    (hSuccProd : (y + 1) * (z + 1) * (r + 1) = r * (4 * 2 ^ w * 11 ^ J * P))
    (hwLo : 2576 ≤ w) (hwHi : w ≤ 7137) (hjle : J ≤ e) (hCap : P ≤ 2 ^ 1180)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e) : False :=
  three_eleven_successors_large_impossible (L := 1236) (cap := 1180) (wMax := 7137)
    (δMax := 2410) hy hz hr hSuccProd (by omega) hwHi hjle hCap (by decide +kernel)
    (by decide +kernel) (by decide) hRaw

/-- Three large eleven-side successors in the binary cases at exponents
5314 and 5318 are impossible. -/
theorem nine_three_eleven_successors_large_1401_impossible {y z r e w J P : ℕ}
    (hy : (2 : ℕ) ^ 1401 ≤ y + 1) (hz : (2 : ℕ) ^ 1401 ≤ z + 1)
    (hr : (2 : ℕ) ^ 1401 ≤ r + 1)
    (hSuccProd : (y + 1) * (z + 1) * (r + 1) = r * (4 * 2 ^ w * 11 ^ J * P))
    (hwLo : 1472 ≤ w) (hwHi : w ≤ 4933) (hjle : J ≤ e) (hCap : P ≤ 2 ^ 1344)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e) : False :=
  three_eleven_successors_large_impossible (L := 1400) (cap := 1344) (wMax := 4933)
    (δMax := 1817) hy hz hr hSuccProd (by omega) hwHi hjle hCap (by decide +kernel)
    (by decide +kernel) (by decide) hRaw

#print axioms three_eleven_successors_large_impossible
#print axioms nine_three_eleven_successors_large_impossible
#print axioms nine_three_eleven_successors_large_1401_impossible

end OMA.Erdos1052Z11NineThreeElevenSuccessorsLarge
