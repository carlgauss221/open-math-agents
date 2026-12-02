import Erdos1052Z11NineTwoElevenChainPrefix

namespace OMA.Erdos1052Z11NineSharedElevenBounds

open private supplier_weight_two_of_idle_weight from Erdos1052Z11NineTwoElevenChainPrefix
open private eleven_weight_dvd_complement_succ from Erdos1052Z11NineThreeElevenHighCases
open private terminal_eleven_divides_shifted_nonseed from Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 5200

private theorem ordered_exponent_bounds {y z r t e j k ell h alpha beta A D F H : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F) (hH : 0 < H)
    (hr : 0 < r) (ht : 0 < t) (hz : 0 < z)
    (hP : A * D * F * H ≤ 2 ^ 203) (hJ : j + k + ell + h ≤ e)
    (hWhigh : alpha + beta ≤ 4933) (hOrder : ell ≤ h)
    (hJSmall : k ≤ 2 → j + k ≤ 64) (hJTwo : 3 ≤ k → j = 2)
    (hraw : 122 * (y * z) = 1 + 11 ^ e)
    (hyForm : y + 1 = 2 * 11 ^ j * A * r * t) (hzForm : z + 1 = 2 * 11 ^ k * D)
    (hrForm : r + 1 = 2 ^ alpha * 11 ^ ell * F) (htForm : t + 1 = 2 ^ beta * 11 ^ h * H) :
    e ≤ 6194 ∧ (j + k ≤ 67 → e ≤ 3364) := by
  have h11Pos (n : ℕ) : 0 < (11 : ℕ) ^ n := Nat.pow_pos (by decide)
  have h11Lt {m n : ℕ} : (11 : ℕ) ^ m < 11 ^ n ↔ m < n :=
    Nat.pow_lt_pow_iff_right (by decide)
  have hADF : A * D * F ≤ 2 ^ 203 := (Nat.le_mul_of_pos_right _ hH).trans hP
  have hAD : A * D ≤ 2 ^ 203 := (Nat.le_mul_of_pos_right _ hF).trans hADF
  have hACap : A ≤ 2 ^ 203 := (Nat.le_mul_of_pos_right _ hD).trans hAD
  have hAF : A * F ≤ 2 ^ 203 := calc
    _ ≤ (A * F) * D := Nat.le_mul_of_pos_right _ hD
    _ = A * D * F := by ring
    _ ≤ _ := hADF
  have hAFH : A * F * H ≤ 2 ^ 203 := calc
    _ ≤ (A * F * H) * D := Nat.le_mul_of_pos_right _ hD
    _ = A * D * F * H := by ring
    _ ≤ _ := hP
  have hWCap : (2 : ℕ) ^ (alpha + beta) ≤ 2 ^ 4933 :=
    Nat.pow_le_pow_right (by decide) hWhigh
  have hAlphaCap : (2 : ℕ) ^ alpha ≤ 2 ^ 4933 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hCoeff488 : (488 : ℕ) * (2 ^ 4933 * 2 ^ 203) < 11 ^ 1488 := by
    decide +kernel
  have hCoeff244 : (244 : ℕ) * (2 ^ 4933 * 2 ^ 203) < 11 ^ 1487 := by
    decide +kernel
  have hPowHi : (11 : ℕ) ^ e < 11 ^ (j + k + ell + h + 1488) := calc
    _ < 122 * (y * z) := by rw [hraw]; omega
    _ ≤ 122 * ((y + 1) * (z + 1)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
    _ ≤ 122 * ((2 * 11 ^ j * A * (r + 1) * (t + 1)) * (z + 1)) := by
      rw [hyForm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.le_succ _)))
    _ = (488 * (2 ^ (alpha + beta) * (A * D * F * H))) * 11 ^ (j + k + ell + h) := by
      rw [hzForm, hrForm, htForm, pow_add (2 : ℕ), pow_add (11 : ℕ) (j + k + ell),
        pow_add (11 : ℕ) (j + k), pow_add (11 : ℕ) j]
      ring
    _ ≤ (488 * (2 ^ 4933 * 2 ^ 203)) * 11 ^ (j + k + ell + h) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hWCap hP))
    _ < 11 ^ 1488 * 11 ^ (j + k + ell + h) := Nat.mul_lt_mul_of_pos_right hCoeff488 (h11Pos _)
    _ = _ := by rw [← pow_add, Nat.add_comm 1488]
  have hExpHi : e ≤ j + k + ell + h + 1487 := by
    have := h11Lt.mp hPowHi
    omega
  let L : ℕ := 244 * 11 ^ j * A * z
  let Q : ℕ := 122 * z + 1
  let B : ℕ := L - Q
  have hQL : Q < L := calc
    Q < 244 * z := by dsimp only [Q]; omega
    _ ≤ L := by
      dsimp only [L]
      have hFactor : 0 < 11 ^ j * A := Nat.mul_pos (h11Pos _) hA
      have hCoeff : 244 ≤ 244 * (11 ^ j * A) := Nat.le_mul_of_pos_right _ hFactor
      rw [Nat.mul_assoc 244]
      exact Nat.mul_le_mul_right _ hCoeff
  have hBPos : 0 < B := Nat.sub_pos_of_lt hQL
  have hBPlus : B + Q = L := Nat.sub_add_cancel hQL.le
  have hBL : B < L := by dsimp only [Q] at hBPlus; omega
  have hIdentity : (11 : ℕ) ^ e + Q = L * r * t := calc
    _ = (1 + 11 ^ e) + 122 * z := by dsimp only [Q]; ring
    _ = 122 * z * (y + 1) := by rw [← hraw]; ring
    _ = _ := by rw [hyForm]; dsimp only [L]; ring
  have hRDvd : (11 : ℕ) ^ ell ∣ r + 1 := by
    rw [hrForm]
    exact ((dvd_refl _).mul_left _).mul_right _
  have hTDvd : (11 : ℕ) ^ h ∣ t + 1 := by
    rw [htForm]
    exact ((dvd_refl _).mul_left _).mul_right _
  have hShiftPos : 0 < L * (r + 1) - B :=
    Nat.sub_pos_of_lt (hBL.trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have hShiftEq : L * r * (t + 1) = 11 ^ e + (L * (r + 1) - B) := by
    rw [Nat.mul_add, Nat.mul_one, ← hIdentity, Nat.mul_add, Nat.mul_one]
    omega
  have hShiftDvd : (11 : ℕ) ^ h ∣ L * (r + 1) - B := by
    have hd := hTDvd.mul_left (L * r)
    rw [hShiftEq] at hd
    exact (Nat.dvd_add_iff_right (pow_dvd_pow 11 (show h ≤ e by omega))).mpr hd
  have hBDvd : (11 : ℕ) ^ ell ∣ B := by
    have hd := Nat.dvd_sub (hRDvd.mul_left L) ((pow_dvd_pow 11 hOrder).trans hShiftDvd)
    rwa [show L * (r + 1) - (L * (r + 1) - B) = B by omega] at hd
  have hzCap : z ≤ 2 * 11 ^ k * D := (Nat.le_succ z).trans_eq hzForm
  have hLCap : L ≤ (488 * (A * D)) * 11 ^ (j + k) := calc
    L ≤ 244 * 11 ^ j * A * (2 * 11 ^ k * D) := Nat.mul_le_mul_left _ hzCap
    _ = _ := by rw [pow_add]; ring
  have hLCap11 : L < 11 ^ (j + k + 62) := calc
    L ≤ (488 * (A * D)) * 11 ^ (j + k) := hLCap
    _ ≤ (488 * 2 ^ 203) * 11 ^ (j + k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hAD)
    _ < 11 ^ 62 * 11 ^ (j + k) := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (h11Pos _)
    _ = _ := by rw [← pow_add, Nat.add_comm 62]
  have hEllBound : ell ≤ j + k + 61 := by
    have := h11Lt.mp ((Nat.le_of_dvd hBPos hBDvd).trans_lt (hBL.trans hLCap11))
    omega
  have hShiftCap : L * (r + 1) < 11 ^ (j + k + ell + 1488) := calc
    _ ≤ ((488 * (A * D)) * 11 ^ (j + k)) * (r + 1) := Nat.mul_le_mul_right _ hLCap
    _ = (488 * (2 ^ alpha * (A * D * F))) * 11 ^ (j + k + ell) := by
      rw [hrForm, pow_add (11 : ℕ) (j + k) ell]
      ring
    _ ≤ (488 * (2 ^ 4933 * 2 ^ 203)) * 11 ^ (j + k + ell) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hAlphaCap hADF))
    _ < 11 ^ 1488 * 11 ^ (j + k + ell) := Nat.mul_lt_mul_of_pos_right hCoeff488 (h11Pos _)
    _ = _ := by rw [← pow_add, Nat.add_comm 1488]
  have hHBound : h ≤ j + k + ell + 1487 := by
    have hp := (Nat.le_of_dvd hShiftPos hShiftDvd).trans (Nat.sub_le _ _)
    have := h11Lt.mp (hp.trans_lt hShiftCap)
    omega
  have hExpOfSmallJK {u : ℕ} (hu : j + k ≤ u) : e ≤ 4 * u + 3096 := by omega
  refine ⟨?_, fun hu => hExpOfSmallJK hu⟩
  by_cases hkSmall : k ≤ 2
  · have := hExpOfSmallJK (hJSmall hkSmall)
    omega
  let K := k - 2
  have hkEq : k = K + 2 := by dsimp only [K]; omega
  have hjTwo : j = 2 := hJTwo (by omega)
  have hy' : y + 1 = 242 * A * (r * t) := by
    rw [hyForm, hjTwo, show (2 : ℕ) * 11 ^ (2 : ℕ) = 242 by decide, Nat.mul_assoc]
  have hKDvd : (11 : ℕ) ^ K ∣ 244 * A * r * t - 1 := by
    simpa only [← Nat.mul_assoc] using
      terminal_eleven_divides_shifted_nonseed hA (Nat.mul_pos hr ht) (by omega)
        (by omega) hraw hy' hzForm
  have hRShiftDvd {m : ℕ} (hmK : m ≤ K) (hmh : m ≤ h) :
      (11 : ℕ) ^ m ∣ 244 * A * r + 1 := by
    have hMul := ((pow_dvd_pow 11 hmh).trans hTDvd).mul_left (244 * A * r)
    have hPos : 0 < 244 * A * r * t := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hA) hr) ht
    rw [show (244 * A * r) * (t + 1) =
        (244 * A * r * t - 1) + (244 * A * r + 1) by rw [Nat.mul_add, Nat.mul_one]; omega] at hMul
    exact (Nat.dvd_add_iff_right ((pow_dvd_pow 11 hmK).trans hKDvd)).mpr hMul
  have hMinEll : min K ell ≤ 60 := by
    let m := min K ell
    have hmK : m ≤ K := min_le_left _ _
    have hmEll : m ≤ ell := min_le_right _ _
    have hMul := ((pow_dvd_pow 11 hmEll).trans hRDvd).mul_left (244 * A)
    have hPos : 0 < 244 * A := Nat.mul_pos (by decide) hA
    rw [show 244 * A * (r + 1) =
        (244 * A * r + 1) + (244 * A - 1) by rw [Nat.mul_add, Nat.mul_one]; omega] at hMul
    have hd := (Nat.dvd_add_iff_right (hRShiftDvd hmK (hmEll.trans hOrder))).mpr hMul
    have hLower := Nat.le_of_dvd (show 0 < 244 * A - 1 by omega) hd
    have hUpper : 244 * A - 1 < 11 ^ 61 :=
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hACap)).trans_lt (by decide +kernel)
    have := h11Lt.mp (hLower.trans_lt hUpper)
    omega
  have hMinH : min K h ≤ ell + 1486 := by
    have hd := hRShiftDvd (min_le_left K h) (min_le_right K h)
    have hLower := Nat.le_of_dvd (Nat.succ_pos _) hd
    have hUpper : 244 * A * r + 1 < 11 ^ (ell + 1487) := calc
      _ ≤ 244 * A * (r + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ = (244 * (2 ^ alpha * (A * F))) * 11 ^ ell := by rw [hrForm]; ring
      _ ≤ (244 * (2 ^ 4933 * 2 ^ 203)) * 11 ^ ell :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hAlphaCap hAF))
      _ < 11 ^ 1487 * 11 ^ ell := Nat.mul_lt_mul_of_pos_right hCoeff244 (h11Pos _)
      _ = _ := by rw [← pow_add, Nat.add_comm 1487]
    have := h11Lt.mp (hLower.trans_lt hUpper)
    omega
  by_cases hKEll : K ≤ ell
  · rw [min_eq_left hKEll] at hMinEll
    have := hExpOfSmallJK (u := 64) (by omega)
    omega
  rw [min_eq_right (show ell ≤ K by omega)] at hMinEll
  by_cases hKH : K ≤ h
  · rw [min_eq_left hKH] at hMinH
    omega
  rw [min_eq_right (show h ≤ K by omega)] at hMinH
  have hKBound : K ≤ ell + h + 1486 := by
    have hPos : 0 < 244 * A * r * t - 1 := by
      have hART := Nat.mul_pos (Nat.mul_pos hA hr) ht
      rw [show 244 * A * r * t = 244 * (A * r * t) by ring]
      omega
    have hLower := Nat.le_of_dvd hPos hKDvd
    have hUpper : 244 * A * r * t - 1 < 11 ^ (ell + h + 1487) := calc
      _ ≤ 244 * A * (r + 1) * (t + 1) := (Nat.sub_le _ _).trans <|
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.le_succ _)
      _ = (244 * (2 ^ (alpha + beta) * (A * F * H))) * 11 ^ (ell + h) := by
        rw [hrForm, htForm, pow_add (2 : ℕ), pow_add (11 : ℕ)]
        ring
      _ ≤ (244 * (2 ^ 4933 * 2 ^ 203)) * 11 ^ (ell + h) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hWCap hAFH))
      _ < 11 ^ 1487 * 11 ^ (ell + h) := Nat.mul_lt_mul_of_pos_right hCoeff244 (h11Pos _)
      _ = _ := by rw [← pow_add, Nat.add_comm 1487]
    have := h11Lt.mp (hLower.trans_lt hUpper)
    omega
  omega

private theorem idle_weight_le {D z k e : ℕ}
    (hD : 0 < D) (hDCap : D ≤ 2 ^ 203) (hk : k ≤ e) (he : e ≤ 6194)
    (hzForm : z + 1 = 2 * 11 ^ k * D) (hzDvd : z ∣ 1 + 11 ^ e) : k ≤ 563 := by
  by_contra! hLarge
  let C := 2 * D
  let q := e / k
  let f := e % k
  have hC : 2 ≤ C := by dsimp only [C]; omega
  have hzC : C * 11 ^ k = z + 1 := by rw [hzForm]; dsimp only [C]; ring
  have hqPos : 0 < q := Nat.div_pos hk (by omega)
  have hqCap : q ≤ 10 := by
    have hq : q < 11 := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).2 (by omega)
    omega
  have hf : f < k := Nat.mod_lt _ (by omega)
  have hSplit : k * q + f = e := Nat.div_add_mod _ _
  have hMod : C * 11 ^ k ≡ 1 [MOD z] := by
    rw [hzC]
    exact Nat.add_modEq_left
  have hPower := (hMod.pow q).mul_right ((11 : ℕ) ^ f)
  rw [mul_pow, ← pow_mul, Nat.mul_assoc, ← pow_add, hSplit, one_pow, one_mul] at hPower
  have hSum : C ^ q * (1 + 11 ^ e) ≡ C ^ q + 11 ^ f [MOD z] := by
    simpa only [Nat.mul_add, Nat.mul_one] using hPower.add_left (C ^ q)
  have hd : z ∣ C ^ q + 11 ^ f := (hSum.dvd_iff (dvd_refl _)).mp (hzDvd.mul_left _)
  have hSumPos : 0 < C ^ q + 11 ^ f := by positivity
  have hPowRemainder : (11 : ℕ) ^ f + 1 ≤ 11 ^ k :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).2 hf
  have hProd : C * 11 ^ k ≤ C ^ q + 11 ^ k := by
    have := Nat.le_of_dvd hSumPos hd
    omega
  have hReduce : (C - 1) * 11 ^ k ≤ C ^ q := by
    rw [Nat.mul_sub_right_distrib, one_mul]
    omega
  have hTop : (11 : ℕ) ^ k ≤ 2 * C ^ (q - 1) := by
    refine Nat.le_of_mul_le_mul_left (c := C) ?_ (by omega)
    calc
      _ ≤ (2 * (C - 1)) * 11 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((C - 1) * 11 ^ k) := by ring
      _ ≤ 2 * C ^ q := Nat.mul_le_mul_left _ hReduce
      _ = _ := by
        have hqSucc : C ^ q = C ^ (q - 1) * C := by
          rw [← pow_succ, show q - 1 + 1 = q by omega]
        rw [hqSucc]
        ring
  have hCMax : C ≤ 2 ^ 204 := calc
    C ≤ 2 * 2 ^ 203 := Nat.mul_le_mul_left 2 hDCap
    _ = _ := by decide +kernel
  have hImpossible : (11 : ℕ) ^ k < 11 ^ 564 := calc
    _ ≤ 2 * C ^ (q - 1) := hTop
    _ ≤ 2 * (2 ^ 204) ^ 9 := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hCMax _).trans (Nat.pow_le_pow_right (by decide +kernel) (by omega)))
    _ < _ := by decide +kernel
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega : 564 ≤ k))) hImpossible

/-- Bounds for the eleven exponent and the idle factor's weight when the
other eleven factor supplies both terminal children. -/
theorem nine_shared_eleven_bounds {y z r t e j k ell h alpha beta A D F H : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F) (hH : 0 < H) (hr : 0 < r) (ht : 0 < t)
    (hP : A * D * F * H ≤ 2 ^ 203) (hmod : e % 4 = 2) (hJ : j + k + ell + h ≤ e)
    (hjWeight : j = padicValNat 11 (y + 1)) (hWlow : 2743 ≤ alpha + beta)
    (hWhigh : alpha + beta ≤ 4933) (hraw : 122 * (y * z) = 1 + 11 ^ e)
    (hyForm : y + 1 = 2 * 11 ^ j * A * r * t) (hzForm : z + 1 = 2 * 11 ^ k * D)
    (hrForm : r + 1 = 2 ^ alpha * 11 ^ ell * F) (htForm : t + 1 = 2 ^ beta * 11 ^ h * H) :
    798 ≤ e ∧ e ≤ 6194 ∧ k ≤ 563 ∧ j + k ≤ 565 ∧
      (k ≤ 2 → j + k ≤ 64 ∧ j ≤ 62) ∧ (3 ≤ k → j = 2) ∧
      (z + 1 ≤ 2 ^ 226 → e ≤ 3362) := by
  have hz : 0 < z := by
    have hProduct : 0 < 122 * (y * z) := by
      rw [hraw, Nat.add_comm]
      exact Nat.succ_pos _
    exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hProduct)
  have hADF : A * D * F ≤ 2 ^ 203 := (Nat.le_mul_of_pos_right _ hH).trans hP
  have hAD : A * D ≤ 2 ^ 203 := (Nat.le_mul_of_pos_right _ hF).trans hADF
  have hDCap : D ≤ 2 ^ 203 := (Nat.le_mul_of_pos_left _ hA).trans hAD
  have hjExp : j ≤ e := by omega
  have hkExp : k ≤ e := by omega
  have hYDiv : (11 : ℕ) ^ j ∣ y + 1 := by
    rw [hyForm]
    exact ((((dvd_refl _).mul_left 2).mul_right A).mul_right r).mul_right t
  have hZDiv : (11 : ℕ) ^ k ∣ z + 1 := by
    rw [hzForm]
    exact ((dvd_refl _).mul_left 2).mul_right D
  have hRawY : (122 * z) * y = 1 + 11 ^ e := by
    rw [show (122 * z) * y = 122 * (y * z) by ring, hraw]
  have hRawZ : (122 * y) * z = 1 + 11 ^ e := by rwa [Nat.mul_assoc]
  have hZDvd := eleven_weight_dvd_complement_succ hjExp hRawY hYDiv
  have hYDvd := eleven_weight_dvd_complement_succ hkExp hRawZ hZDiv
  have hJTwo (hk : 3 ≤ k) : j = 2 :=
    supplier_weight_two_of_idle_weight hk hYDvd hjWeight
  have hJSmall (hk : k ≤ 2) : j + k ≤ 64 ∧ j ≤ 62 := by
    have hZCap : 122 * z + 1 < 11 ^ (k + 61) := calc
      _ ≤ 122 * (z + 1) := by omega
      _ = (244 * D) * 11 ^ k := by rw [hzForm]; ring
      _ ≤ (244 * 2 ^ 203) * 11 ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hDCap)
      _ < 11 ^ 61 * 11 ^ k := Nat.mul_lt_mul_of_pos_right (by decide +kernel)
        (Nat.pow_pos (by decide))
      _ = _ := by rw [← pow_add, Nat.add_comm 61]
    have hjSmall : j < k + 61 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
      ((Nat.le_of_dvd (Nat.succ_pos _) hZDvd).trans_lt hZCap)
    omega
  have hBounds : e ≤ 6194 ∧ (j + k ≤ 67 → e ≤ 3364) := by
    rcases le_total ell h with hOrder | hOrder
    · exact ordered_exponent_bounds hA hD hF hH hr ht hz hP hJ hWhigh hOrder
        (fun hk => (hJSmall hk).1) hJTwo hraw hyForm hzForm hrForm htForm
    · exact ordered_exponent_bounds hA hD hH hF ht hr hz
        (by simpa only [Nat.mul_right_comm (A * D) H F] using hP)
        (by omega) (by omega) hOrder (fun hk => (hJSmall hk).1) hJTwo hraw
        (by simpa only [Nat.mul_right_comm (2 * 11 ^ j * A) t r] using hyForm)
        hzForm htForm hrForm
  have hzDvd : z ∣ 1 + 11 ^ e := by rw [← hRawZ]; exact dvd_mul_left _ _
  have hkBound := idle_weight_le hD hDCap hkExp hBounds.1 hzForm hzDvd
  have hJKBound : j + k ≤ 565 := by
    by_cases hkSmall : k ≤ 2
    · have := (hJSmall hkSmall).1
      omega
    · have := hJTwo (by omega)
      omega
  have heLow : 798 ≤ e := by
    have hrtPos : 0 < r * t := Nat.mul_pos hr ht
    have hyrt : r * t ≤ y := by
      have hCoeff : 2 ≤ 2 * (11 ^ j * A) :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (by decide)) hA)
      have hBound : 2 * (r * t) ≤ y + 1 := calc
        _ ≤ (2 * (11 ^ j * A)) * (r * t) := Nat.mul_le_mul_right _ hCoeff
        _ = _ := by rw [hyForm]; ring
      omega
    have hrWeight : (2 : ℕ) ^ alpha ≤ r + 1 := by
      rw [hrForm]
      exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans (Nat.le_mul_of_pos_right _ hF)
    have htWeight : (2 : ℕ) ^ beta ≤ t + 1 := by
      rw [htForm]
      exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans (Nat.le_mul_of_pos_right _ hH)
    have hrtWeight : (2 : ℕ) ^ 2743 ≤ 4 * (r * t) := calc
      _ ≤ 2 ^ (alpha + beta) := Nat.pow_le_pow_right (by decide) hWlow
      _ ≤ (r + 1) * (t + 1) := by rw [pow_add]; exact Nat.mul_le_mul hrWeight htWeight
      _ ≤ (2 * r) * (2 * t) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
    rw [show (2743 : ℕ) = 2 + 2741 by decide, pow_add, show (2 : ℕ) ^ 2 = 4 by decide] at hrtWeight
    have hrtLower : (2 : ℕ) ^ 2741 ≤ r * t :=
      Nat.le_of_mul_le_mul_left hrtWeight (by decide)
    have hLower : (11 : ℕ) ^ 794 + 1 < 1 + 11 ^ e := calc
      _ < 122 * 2 ^ 2741 := by decide +kernel
      _ ≤ 122 * (r * t) := Nat.mul_le_mul_left _ hrtLower
      _ ≤ 122 * (y * z) := Nat.mul_le_mul_left _ (hyrt.trans (Nat.le_mul_of_pos_right _ hz))
      _ = _ := hraw
    have he794 : 794 < e := (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp (by omega)
    omega
  refine ⟨heLow, hBounds.1, hkBound, hJKBound, hJSmall, hJTwo, ?_⟩
  intro hzSmall
  have hk65 : k ≤ 65 := by
    have hLower := Nat.le_of_dvd (Nat.succ_pos _) hZDiv
    have hPow : (11 : ℕ) ^ k < 11 ^ 66 :=
      (hLower.trans hzSmall).trans_lt (by decide +kernel)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp hPow
    omega
  have hJKSmall : j + k ≤ 67 := by
    by_cases hkSmall : k ≤ 2
    · have := (hJSmall hkSmall).1
      omega
    · have := hJTwo (by omega)
      omega
  have := hBounds.2 hJKSmall
  omega

#print axioms nine_shared_eleven_bounds

end OMA.Erdos1052Z11NineSharedElevenBounds
