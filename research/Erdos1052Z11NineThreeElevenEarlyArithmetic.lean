import Erdos1052Z11NineThreeElevenHighCases
import Erdos1052Z11NineThreeElevenHighCongruences
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeElevenEarlyArithmetic

open private eleven_weight_dvd_complement_succ eleven_weight_dvd_third_difference
  from Erdos1052Z11NineThreeElevenHighCases
open private cofactor_pos_of_successor from Erdos1052Z11NineThreeElevenHighCongruences
open OMA.Erdos1052Z11NineThreeElevenHighCongruences (cancel_eleven_factor_of_sum)

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 4100

private theorem eleven_weights_sum_lower_of_gap {e r y z t A D H F j k h w l cap binaryCut gap weightFloor : ℕ}
    (hA : 0 < A) (hCap : A * D * H ≤ cap) (hw : binaryCut ≤ w)
    (hRaw : 122 * (y * z * t) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (ht : t + 1 = 2 * 11 ^ h * H) (hR : r + 1 = 2 ^ w * 11 ^ l * F)
    (hCorrectionCap : 1 + 1464 * cap * 11 ^ (weightFloor - 1) ≤ gap)
    (hGap : (11 : ℕ) ^ e % 2 ^ binaryCut + gap < 2 ^ binaryCut) : weightFloor ≤ j + k + h := by
  by_contra! hSmall
  let d := 1 + 122 * z * t * (2 * 11 ^ j * A + 1)
  have hdPos : 0 < d := by dsimp only [d]; omega
  have hzCap : z ≤ 2 * 11 ^ k * D := hz ▸ Nat.le_succ z
  have htCap : t ≤ 2 * 11 ^ h * H := ht ▸ Nat.le_succ t
  have hJPos : 0 < (11 : ℕ) ^ j * A := Nat.mul_pos (Nat.pow_pos (by decide)) hA
  have hCoeff : 2 * 11 ^ j * A + 1 ≤ 3 * 11 ^ j * A := by
    rw [Nat.mul_assoc 2, Nat.mul_assoc 3]
    omega
  have hdCap : d ≤ 1 + 1464 * cap * 11 ^ (weightFloor - 1) := calc
    _ ≤ 1 + 122 * (2 * 11 ^ k * D) * (2 * 11 ^ h * H) * (3 * 11 ^ j * A) :=
      Nat.add_le_add_left (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 122 hzCap) htCap) hCoeff) 1
    _ = 1 + 1464 * (A * D * H) * 11 ^ (j + k + h) := by
      rw [pow_add (11 : ℕ) (j + k) h, pow_add (11 : ℕ) j k]
      ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 1464 hCap)
      (Nat.pow_le_pow_right (by decide) (show j + k + h ≤ (weightFloor - 1) by omega))) 1
  have hCorrection : 11 ^ e + d = 244 * 11 ^ j * A * z * t * (r + 1) := calc
    _ = (1 + 11 ^ e) + 122 * z * t * (2 * 11 ^ j * A + 1) := by dsimp only [d]; ring
    _ = 122 * z * t * (y + 1) + 122 * z * t * (2 * 11 ^ j * A) := by rw [← hRaw]; ring
    _ = _ := by rw [hy]; ring
  have hrDiv : (2 : ℕ) ^ binaryCut ∣ r + 1 := by
    rw [hR]
    exact ((pow_dvd_pow 2 hw).mul_right _).mul_right _
  have hDvd : (2 : ℕ) ^ binaryCut ∣ 11 ^ e + d := hCorrection ▸ hrDiv.mul_left _
  have hdUpper : d ≤ gap := hdCap.trans hCorrectionCap
  have hLess : 11 ^ e % 2 ^ binaryCut + d < 2 ^ binaryCut :=
    (Nat.add_le_add_left hdUpper _).trans_lt hGap
  have hdLess : d < 2 ^ binaryCut := (Nat.le_add_left d _).trans_lt hLess
  have hZero := Nat.mod_eq_zero_of_dvd hDvd
  rw [Nat.add_mod, Nat.mod_eq_of_lt hdLess, Nat.mod_eq_of_lt hLess] at hZero
  omega

/-- The upper gap and the cofactor bound determine which idle factor
supplies the large eleven divisor of the appropriate complement. -/
theorem three_eleven_cases_of_gap
    {e r y z t A D H F j k h w l cap binaryCut gap weightFloor idleCut testCut : ℕ}
    (hyPos : 0 < y) (hzPos : 0 < z) (htPos : 0 < t)
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * H * F ≤ cap) (hOrder : h ≤ k)
    (hje : j ≤ e) (hke : k ≤ e) (hhe : h ≤ e) (hw : binaryCut ≤ w)
    (hRaw : 122 * (y * z * t) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (ht : t + 1 = 2 * 11 ^ h * H) (hR : r + 1 = 2 ^ w * 11 ^ l * F)
    (hCorrectionCap : 1 + 1464 * cap * 11 ^ (weightFloor - 1) ≤ gap)
    (hTestCap : 488 * cap + 1 < 11 ^ testCut) (hTestIdle : testCut ≤ idleCut)
    (hTestFloor : 3 * testCut ≤ weightFloor)
    (hGap : (11 : ℕ) ^ e % 2 ^ binaryCut + gap < 2 ^ binaryCut) :
    (idleCut ≤ h ∧ j = 0 ∧ (11 : ℕ) ^ h ∣ 122 * y - 1) ∨
      (h < idleCut ∧ j + h ≤ idleCut - 1 ∧ weightFloor - (idleCut - 1) ≤ k ∧
        (11 : ℕ) ^ k ∣ 122 * y * t + 1) := by
  have hTestPos : 0 < testCut := by
    by_contra! hSmall
    rw [show testCut = 0 by omega, pow_zero] at hTestCap
    omega
  have hADH : A * D * H ≤ cap := (Nat.le_mul_of_pos_right _ hF).trans hCap
  have hDH : D * H ≤ cap := (Nat.le_mul_of_pos_left _ hA).trans
    (by simpa only [Nat.mul_assoc] using hADH)
  have hHCap : H ≤ cap := (Nat.le_mul_of_pos_left _ hD).trans hDH
  have hSum := eleven_weights_sum_lower_of_gap hA hADH hw hRaw hy hz ht hR hCorrectionCap hGap
  have hYDiv : (11 : ℕ) ^ j ∣ y + 1 := by
    rw [hy]
    exact (((dvd_refl _).mul_left 2).mul_right A).mul_right r
  have hZDiv : (11 : ℕ) ^ k ∣ z + 1 := by
    rw [hz]
    exact ((dvd_refl _).mul_left 2).mul_right D
  have hTDiv : (11 : ℕ) ^ h ∣ t + 1 := by
    rw [ht]
    exact ((dvd_refl _).mul_left 2).mul_right H
  have hRawT : 122 * (t * y * z) = 1 + 11 ^ e := by
    rw [show 122 * (t * y * z) = 122 * (y * z * t) by ring, hRaw]
  have hZero : j = 0 ∨ k = 0 ∨ h = 0 := by
    by_contra! hAll
    have hDvdT := eleven_weight_dvd_third_difference (a := 1) (show 1 ≤ e by omega)
      htPos hyPos hzPos hRawT
      ((pow_dvd_pow 11 (show 1 ≤ j by omega)).trans hYDiv)
      ((pow_dvd_pow 11 (show 1 ≤ k by omega)).trans hZDiv)
    have hPlusT := (pow_dvd_pow 11 (show 1 ≤ h by omega)).trans hTDiv
    have hConstDvd := Nat.dvd_sub (hPlusT.mul_left 122) hDvdT
    rw [show 122 * (t + 1) - (122 * t - 1) = 123 by rw [Nat.mul_add]; omega] at hConstDvd
    exact (by decide : ¬ (11 : ℕ) ^ 1 ∣ 123) hConstDvd
  by_cases hh : idleCut ≤ h
  · exact Or.inl ⟨hh, by omega, eleven_weight_dvd_third_difference hhe hyPos hzPos htPos hRaw
      ((pow_dvd_pow 11 hOrder).trans hZDiv) hTDiv⟩
  have hSmall : j + h ≤ idleCut - 1 := by
    by_cases hj : j = 0
    · omega
    have hhZero : h = 0 := by omega
    have htTwo : t + 1 = 2 * H := by simpa only [hhZero, pow_zero, Nat.mul_one] using ht
    have hOneSmall : ¬ (testCut ≤ j ∧ testCut ≤ k) := by
      rintro ⟨hjTest, hkTest⟩
      have hDvd := eleven_weight_dvd_third_difference (hjTest.trans hje) htPos hyPos hzPos hRawT
        ((pow_dvd_pow 11 hjTest).trans hYDiv) ((pow_dvd_pow 11 hkTest).trans hZDiv)
      have hBound : 122 * t - 1 < 11 ^ testCut := calc
        _ < 122 * (t + 1) := by omega
        _ = 244 * H := by rw [htTwo]; ring
        _ ≤ 244 * cap := Nat.mul_le_mul_left _ hHCap
        _ ≤ 488 * cap + 1 := by omega
        _ < _ := hTestCap
      exact hBound.not_ge (Nat.le_of_dvd (by omega) hDvd)
    have hkTest : testCut ≤ k := by
      by_contra! hkSmall
      have hRawY : (122 * (z * t)) * y = 1 + 11 ^ e := by
        rw [show (122 * (z * t)) * y = 122 * (y * z * t) by ring, hRaw]
      have hComplement := eleven_weight_dvd_complement_succ hje hRawY hYDiv
      have hzCap : z ≤ 2 * 11 ^ k * D := hz ▸ Nat.le_succ z
      have htCap : t ≤ 2 * H := htTwo ▸ Nat.le_succ t
      have hBound : 122 * (z * t) + 1 < 11 ^ (k + testCut) := calc
        _ ≤ 122 * ((2 * 11 ^ k * D) * (2 * H)) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul hzCap htCap)) 1
        _ = 488 * (D * H) * 11 ^ k + 1 := by ring
        _ ≤ 488 * cap * 11 ^ k + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hDH)) 1
        _ ≤ 488 * cap * 11 ^ k + 11 ^ k :=
          Nat.add_le_add_left (Nat.succ_le_of_lt (Nat.pow_pos (by decide))) _
        _ = (488 * cap + 1) * 11 ^ k := by ring
        _ < 11 ^ testCut * 11 ^ k := Nat.mul_lt_mul_of_pos_right hTestCap
          (Nat.pow_pos (by decide))
        _ = _ := by rw [← pow_add, Nat.add_comm testCut k]
      have hjSmall : j < k + testCut := (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
        ((Nat.le_of_dvd (Nat.succ_pos _) hComplement).trans_lt hBound)
      omega
    have hjSmall : ¬ testCut ≤ j := fun hjTest => hOneSmall ⟨hjTest, hkTest⟩
    omega
  have hRawZ : (122 * y * t) * z = 1 + 11 ^ e := by
    rw [show (122 * y * t) * z = 122 * (y * z * t) by ring, hRaw]
  exact Or.inr ⟨by omega, hSmall, by omega,
    eleven_weight_dvd_complement_succ hke hRawZ hZDiv⟩

/-- The upper bound on the summand forces a valuation cutoff and gives
the congruence with the full modulus left after cancellation. -/
theorem cancel_eleven_factor_exact {c d V l L cut cap : ℕ}
    (hEq : c + d = 11 ^ l * V) (hc : (11 : ℕ) ^ L ∣ c)
    (hdPos : 0 < d) (hdCap : d ≤ cap) (hCut : cap < 11 ^ cut) (hExp : cut ≤ L) :
    l < cut ∧ 0 < d / 11 ^ l ∧ d / 11 ^ l ≤ cap / 11 ^ l ∧
      V ≡ d / 11 ^ l [MOD 11 ^ (L - l)] := by
  obtain ⟨hl, hvPos, hvCap, _⟩ :=
    cancel_eleven_factor_of_sum (M := 0) hEq hc hdPos hdCap hCut (by omega)
  have hlL : l ≤ L := by omega
  have hcl : (11 : ℕ) ^ l ∣ c := (pow_dvd_pow 11 hlL).trans hc
  have hSuml : (11 : ℕ) ^ l ∣ c + d := by
    rw [hEq]
    exact dvd_mul_right _ _
  have hdl := (Nat.dvd_add_iff_right hcl).mpr hSuml
  have hQuotient : (11 : ℕ) ^ l * (d / 11 ^ l) = d := Nat.mul_div_cancel' hdl
  have hMod : (11 : ℕ) ^ l * V ≡ 11 ^ l * (d / 11 ^ l) [MOD 11 ^ l * 11 ^ (L - l)] := by
    rw [← pow_add (11 : ℕ) l (L - l), Nat.add_sub_of_le hlL, ← hEq, hQuotient]
    simpa only [Nat.zero_add] using hc.modEq_zero_nat.add_right d
  exact ⟨hl, hvPos, hvCap, Nat.ModEq.mul_left_cancel' (Nat.pow_pos (by decide : 0 < (11 : ℕ))).ne' hMod⟩

private theorem congruence_both_idle_of_cap {y r A F w l h j cap idleCut c cut : ℕ}
    (hyPos : 0 < y) (hCap : A * F ≤ cap)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hR : r + 1 = 2 ^ w * 11 ^ l * F)
    (hCase : idleCut ≤ h ∧ j = 0 ∧ (11 : ℕ) ^ h ∣ 122 * y - 1)
    (hCofactorCap : 244 * cap + 123 ≤ 244 * 2 ^ c + 1)
    (hCut : 244 * 2 ^ c + 1 < 11 ^ cut) (hExp : cut ≤ idleCut) :
    l < cut ∧ ∃ x v : ℕ, 0 < x ∧ x ≤ 244 * 2 ^ c ∧ 0 < v ∧
      v ≤ (244 * 2 ^ c + 1) / 11 ^ l ∧ x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (idleCut - l)] := by
  obtain ⟨hWeight, hj, hDiv⟩ := hCase
  have hy0 : y + 1 = 2 * A * r := by simpa only [hj, pow_zero, mul_one] using hy
  have hA : 0 < A := by
    by_contra hNot
    simp [show A = 0 by omega] at hy0
  have hF := cofactor_pos_of_successor hR
  let u : ℕ := 122 * y - 1
  let d : ℕ := 244 * A + 123
  let x : ℕ := 244 * A * F
  have hyLower : 1 ≤ 122 * y := Nat.mul_pos (by decide) hyPos
  have hEq : u + d = (11 : ℕ) ^ l * (x * 2 ^ w) := calc
    _ = 122 * (y + 1) + 244 * A := by dsimp only [u, d]; omega
    _ = 244 * A * (r + 1) := by rw [hy0]; ring
    _ = _ := by rw [hR]; dsimp only [x]; ring
  have hACap := (Nat.le_mul_of_pos_right A hF).trans hCap
  have hdPos : 0 < d := Nat.add_pos_right _ (by decide)
  have hdCap : d ≤ 244 * 2 ^ c + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 244 hACap) 123).trans hCofactorCap
  have hxPos : 0 < x := Nat.mul_pos (Nat.mul_pos (by decide) hA) hF
  have hxCap : x ≤ 244 * 2 ^ c := calc
    x = 244 * (A * F) := by dsimp only [x]; rw [Nat.mul_assoc]
    _ ≤ 244 * cap := Nat.mul_le_mul_left _ hCap
    _ ≤ _ := by omega
  have huDiv : (11 : ℕ) ^ idleCut ∣ u := (pow_dvd_pow 11 hWeight).trans hDiv
  obtain ⟨hl, hvPos, hvCap, hCong⟩ := cancel_eleven_factor_exact hEq huDiv hdPos hdCap hCut hExp
  exact ⟨hl, x, d / 11 ^ l, hxPos, hxCap, hvPos, hvCap, hCong⟩

private theorem congruence_small_idle_of_cap {y t r A D F w l h j k cap idleCut L c cut : ℕ}
    (htPos : 0 < t) (hCap : A * D * F ≤ cap)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (ht : t + 1 = 2 * 11 ^ h * D)
    (hR : r + 1 = 2 ^ w * 11 ^ l * F)
    (hCase : h < idleCut ∧ j + h ≤ idleCut - 1 ∧ L ≤ k ∧ (11 : ℕ) ^ k ∣ 122 * y * t + 1)
    (hCofactorCap : 732 * cap * 11 ^ (idleCut - 1) ≤ 244 * 2 ^ c)
    (hCut : 244 * 2 ^ c + 1 < 11 ^ cut) (hExp : cut ≤ L) :
    l < cut ∧ ∃ x v : ℕ, 0 < x ∧ x ≤ 244 * 2 ^ c ∧ 0 < v ∧
      v ≤ (244 * 2 ^ c + 1) / 11 ^ l ∧ x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (L - l)] := by
  obtain ⟨_, hWeight, hk, hDiv⟩ := hCase
  have hA : 0 < A := by
    by_contra hNot
    simp [show A = 0 by omega] at hy
  have hF := cofactor_pos_of_successor hR
  let a : ℕ := 11 ^ j * A
  let u : ℕ := 122 * y * t + 1
  let d : ℕ := 122 * t * (2 * a + 1) - 1
  let x : ℕ := 244 * a * t * F
  have haPos : 0 < a := Nat.mul_pos (Nat.pow_pos (by decide)) hA
  have hBeforeSub : 1 < 122 * t * (2 * a + 1) := calc
    1 < (122 : ℕ) := by decide
    _ ≤ 122 * t := Nat.le_mul_of_pos_right _ htPos
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hdPos : 0 < d := by dsimp only [d]; omega
  have hdSucc : d + 1 = 122 * t * (2 * a + 1) := Nat.sub_add_cancel hBeforeSub.le
  have hyA : y + 1 = 2 * a * r := by rw [hy]; dsimp only [a]; ring
  have hEq : u + d = (11 : ℕ) ^ l * (x * 2 ^ w) := calc
    _ = 122 * y * t + (d + 1) := by dsimp only [u]; ac_rfl
    _ = 122 * t * (y + 1) + 244 * a * t := by rw [hdSucc]; ring
    _ = 244 * a * t * (r + 1) := by rw [hyA]; ring
    _ = _ := by rw [hR]; dsimp only [x]; ring
  have htCap : t ≤ 2 * 11 ^ h * D := (Nat.le_succ t).trans_eq ht
  have hAD := (Nat.le_mul_of_pos_right (A * D) hF).trans hCap
  have hPower : (11 : ℕ) ^ (j + h) ≤ 11 ^ (idleCut - 1) :=
    Nat.pow_le_pow_right (by decide) hWeight
  have hdCap : d ≤ 244 * 2 ^ c + 1 := calc
    d ≤ 122 * t * (2 * a + 1) := Nat.sub_le _ _
    _ ≤ 122 * (2 * 11 ^ h * D) * (3 * a) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ htCap) (by omega)
    _ = 732 * (A * D) * 11 ^ (j + h) := by dsimp only [a]; rw [pow_add]; ring
    _ ≤ 732 * cap * 11 ^ (idleCut - 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hAD) hPower
    _ ≤ 244 * 2 ^ c := hCofactorCap
    _ ≤ _ := Nat.le_succ _
  have hxPos : 0 < x := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) haPos) htPos) hF
  have hxCap : x ≤ 244 * 2 ^ c := calc
    x ≤ 244 * a * (2 * 11 ^ h * D) * F :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htCap)
    _ = 488 * (A * D * F) * 11 ^ (j + h) := by dsimp only [a]; rw [pow_add]; ring
    _ ≤ 732 * cap * 11 ^ (idleCut - 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide : 488 ≤ 732) hCap) hPower
    _ ≤ _ := hCofactorCap
  have huDiv : (11 : ℕ) ^ L ∣ u := (pow_dvd_pow 11 hk).trans hDiv
  obtain ⟨hl, hvPos, hvCap, hCong⟩ := cancel_eleven_factor_exact hEq huDiv hdPos hdCap hCut hExp
  exact ⟨hl, x, d / 11 ^ l, hxPos, hxCap, hvPos, hvCap, hCong⟩

private theorem three_eleven_early_arithmetic_of_gap
    {e r y z t A D H F j k h w l cap binaryCut gap weightFloor idleCut testCut a b cutA cutB : ℕ}
    (hyPos : 0 < y) (hzPos : 0 < z) (htPos : 0 < t)
    (hA : 0 < A) (hD : 0 < D) (hH : 0 < H) (hF : 0 < F)
    (hCap : A * D * H * F ≤ cap) (hOrder : h ≤ k)
    (hje : j ≤ e) (hke : k ≤ e) (hhe : h ≤ e) (hw : binaryCut ≤ w)
    (hRaw : 122 * (y * z * t) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (ht : t + 1 = 2 * 11 ^ h * H) (hR : r + 1 = 2 ^ w * 11 ^ l * F)
    (hCorrectionCap : 1 + 1464 * cap * 11 ^ (weightFloor - 1) ≤ gap)
    (hTestCap : 488 * cap + 1 < 11 ^ testCut) (hTestIdle : testCut ≤ idleCut)
    (hTestFloor : 3 * testCut ≤ weightFloor)
    (haCap : 244 * cap + 123 ≤ 244 * 2 ^ a + 1)
    (haCut : 244 * 2 ^ a + 1 < 11 ^ cutA) (haExp : cutA ≤ idleCut)
    (hbCap : 732 * cap * 11 ^ (idleCut - 1) ≤ 244 * 2 ^ b)
    (hbCut : 244 * 2 ^ b + 1 < 11 ^ cutB) (hbExp : cutB ≤ weightFloor - (idleCut - 1))
    (hGap : (11 : ℕ) ^ e % 2 ^ binaryCut + gap < 2 ^ binaryCut) :
    (l < cutA ∧ ∃ x v : ℕ, 0 < x ∧ x ≤ 244 * 2 ^ a ∧ 0 < v ∧
      v ≤ (244 * 2 ^ a + 1) / 11 ^ l ∧ x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (idleCut - l)]) ∨
    (l < cutB ∧ ∃ x v : ℕ, 0 < x ∧ x ≤ 244 * 2 ^ b ∧ 0 < v ∧
      v ≤ (244 * 2 ^ b + 1) / 11 ^ l ∧
      x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (weightFloor - (idleCut - 1) - l)]) := by
  rcases three_eleven_cases_of_gap hyPos hzPos htPos hA hD hF hCap hOrder hje hke hhe hw
      hRaw hy hz ht hR hCorrectionCap hTestCap hTestIdle hTestFloor hGap with hBoth | hSmall
  · have hAF : A * F ≤ cap := calc
      _ ≤ (A * F) * (D * H) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hD hH)
      _ = A * D * H * F := by ring
      _ ≤ _ := hCap
    exact Or.inl (congruence_both_idle_of_cap hyPos hAF hy hR hBoth haCap haCut haExp)
  · have hAHF : A * H * F ≤ cap := calc
      _ ≤ (A * H * F) * D := Nat.le_mul_of_pos_right _ hD
      _ = A * D * H * F := by ring
      _ ≤ _ := hCap
    exact Or.inr (congruence_small_idle_of_cap htPos hAHF hy ht hR hSmall hbCap hbCut hbExp)

/-- The first early cofactor bound gives one of the two asymmetric congruences
with the exact residual eleven power. -/
theorem three_eleven_early_arithmetic_203 {e r y z t A D H F j k h w l : ℕ}
    (hyPos : 0 < y) (hzPos : 0 < z) (htPos : 0 < t)
    (hA : 0 < A) (hD : 0 < D) (hH : 0 < H) (hF : 0 < F)
    (hCap : A * D * H * F ≤ 2 ^ 203) (hOrder : h ≤ k)
    (hje : j ≤ e) (hke : k ≤ e) (hhe : h ≤ e) (hw : 2742 ≤ w)
    (hRaw : 122 * (y * z * t) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (ht : t + 1 = 2 * 11 ^ h * H) (hR : r + 1 = 2 ^ w * 11 ^ l * F)
    (hGap : (11 : ℕ) ^ e % 2 ^ 2742 + 2 ^ 2722 < 2 ^ 2742) :
    (l < 62 ∧ ∃ x v : ℕ, 0 < x ∧ x ≤ 244 * 2 ^ 204 ∧ 0 < v ∧
      v ≤ (244 * 2 ^ 204 + 1) / 11 ^ l ∧ x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (182 - l)]) ∨
    (l < 243 ∧ ∃ x v : ℕ, 0 < x ∧ x ≤ 244 * 2 ^ 831 ∧ 0 < v ∧
      v ≤ (244 * 2 ^ 831 + 1) / 11 ^ l ∧ x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (545 - l)]) := by
  exact three_eleven_early_arithmetic_of_gap
    (weightFloor := 726) (idleCut := 182) (testCut := 70)
    (a := 204) (b := 831) (cutA := 62) (cutB := 243)
    hyPos hzPos htPos hA hD hH hF hCap hOrder hje hke hhe hw hRaw hy hz ht hR
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) hGap

/-- The second early cofactor bound gives one of the two asymmetric congruences
with the exact residual eleven power. -/
theorem three_eleven_early_arithmetic_253 {e r y z t A D H F j k h w l : ℕ}
    (hyPos : 0 < y) (hzPos : 0 < z) (htPos : 0 < t)
    (hA : 0 < A) (hD : 0 < D) (hH : 0 < H) (hF : 0 < F)
    (hCap : A * D * H * F ≤ 2 ^ 253) (hOrder : h ≤ k)
    (hje : j ≤ e) (hke : k ≤ e) (hhe : h ≤ e) (hw : 3102 ≤ w)
    (hRaw : 122 * (y * z * t) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (ht : t + 1 = 2 * 11 ^ h * H) (hR : r + 1 = 2 ^ w * 11 ^ l * F)
    (hGap : (11 : ℕ) ^ e % 2 ^ 3102 + 2 ^ 3084 < 2 ^ 3102) :
    (l < 76 ∧ ∃ x v : ℕ, 0 < x ∧ x ≤ 244 * 2 ^ 254 ∧ 0 < v ∧
      v ≤ (244 * 2 ^ 254 + 1) / 11 ^ l ∧ x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (205 - l)]) ∨
    (l < 281 ∧ ∃ x v : ℕ, 0 < x ∧ x ≤ 244 * 2 ^ 961 ∧ 0 < v ∧
      v ≤ (244 * 2 ^ 961 + 1) / 11 ^ l ∧ x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (612 - l)]) := by
  exact three_eleven_early_arithmetic_of_gap
    (weightFloor := 816) (idleCut := 205) (testCut := 80)
    (a := 254) (b := 961) (cutA := 76) (cutB := 281)
    hyPos hzPos htPos hA hD hH hF hCap hOrder hje hke hhe hw hRaw hy hz ht hR
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) hGap

#print axioms three_eleven_cases_of_gap
#print axioms cancel_eleven_factor_exact
#print axioms three_eleven_early_arithmetic_203
#print axioms three_eleven_early_arithmetic_253

end OMA.Erdos1052Z11NineThreeElevenEarlyArithmetic
