import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NineThreeNonseedElevenPower

set_option Elab.async false
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 5000

private theorem cast_neg_one_of_succ_dvd {M p : ℕ} (hDiv : M ∣ p + 1) :
    (p : ZMod M) = -1 := by
  have hZero : ((p + 1 : ℕ) : ZMod M) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hDiv
  have hSum : (p : ZMod M) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using hZero
  calc
    (p : ZMod M) = ((p : ZMod M) + 1) - 1 := by ring
    _ = -1 := by rw [hSum, zero_sub]

private theorem raw_cast_eq_123 {w e A r s t : ℕ} (hw : w ≤ e)
    (hRaw : 244 * A * r * s * t = 11 ^ e + 123) :
    244 * (A : ZMod (11 ^ w)) * r * s * t = 123 := by
  have hZero : ((11 ^ e : ℕ) : ZMod (11 ^ w)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 11 hw)
  have h := congrArg (fun n : ℕ => (n : ZMod (11 ^ w))) hRaw
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hZero, zero_add] using h

private theorem dvd_add_of_cast_neg_eq {M x y : ℕ}
    (h : -(x : ZMod M) = y) : M ∣ x + y := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, ← h, add_neg_cancel]

/-- Three increasing 11-adic successor exponents bound the size of the 11 seed. -/
theorem three_direct_nonseeds_eleven_power_lt_sorted
    {e r s t a b c j k l A D F J C L : ℕ}
    (he : 1 ≤ e) (hr : 0 < r) (hs : 0 < s) (_ht : 0 < t)
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F) (hJ : 0 < J)
    (hCap : A * D * F * J ≤ C) (hCut : 244 * C + 123 < 11 ^ L)
    (hRaw : 244 * A * r * s * t = 11 ^ e + 123)
    (hRForm : r + 1 = 2 ^ a * 11 ^ j * D)
    (hSForm : s + 1 = 2 ^ b * 11 ^ k * F)
    (hTForm : t + 1 = 2 ^ c * 11 ^ l * J)
    (hjk : j ≤ k) (hkl : k ≤ l) :
    (11 : ℕ) ^ e < 11 ^ (8 * L) * 2 ^ (4 * (a + b + c)) := by
  have hARPos : 0 < A * r := Nat.mul_pos hA hr
  have hARSPos : 0 < A * r * s := Nat.mul_pos hARPos hs
  have htBound : t + 1 ≤ 11 ^ e := by
    have hSize : 244 * t ≤ 11 ^ e + 123 := calc
      244 * t ≤ (244 * t) * (A * r * s) := Nat.le_mul_of_pos_right _ hARSPos
      _ = 244 * A * r * s * t := by ac_rfl
      _ = 11 ^ e + 123 := hRaw
    have hEleven : 11 ≤ (11 : ℕ) ^ e :=
      (pow_one 11).symm.le.trans (Nat.pow_le_pow_right (by decide) he)
    omega
  have hl : l ≤ e := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
    calc
      (11 : ℕ) ^ l ≤ 11 ^ l * (2 ^ c * J) :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos (by decide) _) hJ)
      _ = t + 1 := by rw [hTForm]; ac_rfl
      _ ≤ 11 ^ e := htBound
  have hRDvd : (11 : ℕ) ^ j ∣ r + 1 := ⟨2 ^ a * D, by rw [hRForm]; ac_rfl⟩
  have hSDvd : (11 : ℕ) ^ k ∣ s + 1 := ⟨2 ^ b * F, by rw [hSForm]; ac_rfl⟩
  have hTDvd : (11 : ℕ) ^ l ∣ t + 1 := ⟨2 ^ c * J, by rw [hTForm]; ac_rfl⟩
  have hCoeff : 123 < 244 * A * r := by
    have h : 244 ≤ 244 * (A * r) := Nat.le_mul_of_pos_right _ hARPos
    rw [← Nat.mul_assoc] at h
    omega
  have hJDiv : (11 : ℕ) ^ j ∣ 244 * A + 123 := by
    have h := raw_cast_eq_123 (hjk.trans (hkl.trans hl)) hRaw
    rw [cast_neg_one_of_succ_dvd hRDvd,
      cast_neg_one_of_succ_dvd ((pow_dvd_pow 11 hjk).trans hSDvd),
      cast_neg_one_of_succ_dvd ((pow_dvd_pow 11 (hjk.trans hkl)).trans hTDvd)] at h
    apply dvd_add_of_cast_neg_eq
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_neg_one, neg_neg] using h
  have hKDiv : (11 : ℕ) ^ k ∣ 244 * A * r - 123 := by
    have h := raw_cast_eq_123 (hkl.trans hl) hRaw
    rw [cast_neg_one_of_succ_dvd hSDvd,
      cast_neg_one_of_succ_dvd ((pow_dvd_pow 11 hkl).trans hTDvd)] at h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hCoeff.le]
    simp only [Nat.cast_mul, Nat.cast_ofNat] at *
    rw [show 244 * (A : ZMod (11 ^ k)) * r = 123 by
      simpa only [mul_neg_one, neg_neg] using h, sub_self]
  have hLDiv : (11 : ℕ) ^ l ∣ 244 * A * r * s + 123 := by
    have h := raw_cast_eq_123 hl hRaw
    rw [cast_neg_one_of_succ_dvd hTDvd] at h
    apply dvd_add_of_cast_neg_eq
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_neg_one] using h
  let X : ℕ := 2 ^ a
  let Y : ℕ := 2 ^ b
  let Z : ℕ := 2 ^ c
  let R : ℕ := 11 ^ j
  let S : ℕ := 11 ^ k
  let T : ℕ := 11 ^ l
  let W : ℕ := 11 ^ L
  change 244 * C + 123 < W at hCut
  change r + 1 = X * R * D at hRForm
  change s + 1 = Y * S * F at hSForm
  change t + 1 = Z * T * J at hTForm
  have hCapADF : A * D * F ≤ C := (Nat.le_mul_of_pos_right _ hJ).trans hCap
  have hCapAD : A * D ≤ C := (Nat.le_mul_of_pos_right _ hF).trans hCapADF
  have hCapA : A ≤ C := (Nat.le_mul_of_pos_right _ hD).trans hCapAD
  have hBase : 244 * C < W := (Nat.le_add_right _ _).trans_lt hCut
  have hR : R ≤ W := calc
    R ≤ 244 * A + 123 := Nat.le_of_dvd (Nat.zero_lt_succ 122 |>.trans_le
      (Nat.le_add_left _ _)) hJDiv
    _ ≤ 244 * C + 123 := Nat.add_le_add_right (Nat.mul_le_mul_left 244 hCapA) 123
    _ ≤ W := hCut.le
  have hS : S ≤ W ^ 2 * X := calc
    S ≤ 244 * A * r - 123 := Nat.le_of_dvd (Nat.sub_pos_of_lt hCoeff) hKDiv
    _ ≤ 244 * A * r := Nat.sub_le _ _
    _ ≤ 244 * A * (r + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ = (244 * (A * D)) * (X * R) := by rw [hRForm]; ac_rfl
    _ ≤ (244 * C) * (X * R) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCapAD)
    _ ≤ W * (X * W) := Nat.mul_le_mul hBase.le (Nat.mul_le_mul_left X hR)
    _ = W ^ 2 * X := by ring
  let V : ℕ := X * Y * (R * S)
  have hVPos : 0 < V := by dsimp only [V, X, Y, R, S]; positivity
  have hT : T ≤ W ^ 4 * X ^ 2 * Y := calc
    T ≤ 244 * A * r * s + 123 := Nat.le_of_dvd
      ((Nat.zero_lt_succ 122).trans_le (Nat.le_add_left _ _)) hLDiv
    _ ≤ 244 * A * (r + 1) * (s + 1) + 123 :=
      Nat.add_le_add_right
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.le_succ _)) _
    _ = (244 * (A * D * F)) * V + 123 := by rw [hRForm, hSForm]; dsimp only [V]; ac_rfl
    _ ≤ (244 * C) * V + 123 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCapADF)) _
    _ ≤ (244 * C + 123) * V := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hVPos) _
    _ ≤ W * (X * Y * (W * (W ^ 2 * X))) :=
      Nat.mul_le_mul hCut.le (Nat.mul_le_mul_left _ (Nat.mul_le_mul hR hS))
    _ = W ^ 4 * X ^ 2 * Y := by ring
  let VAll : ℕ := X * Y * Z * (R * S * T)
  have hVAllPos : 0 < VAll := by dsimp only [VAll, X, Y, Z, R, S, T]; positivity
  have hWeight : X ^ 4 * Y ^ 2 * Z ≤ (2 : ℕ) ^ (4 * (a + b + c)) := by
    dsimp only [X, Y, Z]
    rw [← pow_mul (2 : ℕ) a 4, ← pow_mul (2 : ℕ) b 2, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  calc
    (11 : ℕ) ^ e ≤ 244 * A * r * s * t := by rw [hRaw]; exact Nat.le_add_right _ _
    _ ≤ 244 * A * (r + 1) * (s + 1) * (t + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _))
        (Nat.le_succ _)) (Nat.le_succ _)
    _ = (244 * (A * D * F * J)) * VAll := by
      rw [hRForm, hSForm, hTForm]; dsimp only [VAll]; ac_rfl
    _ ≤ (244 * C) * VAll := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCap)
    _ < W * VAll := Nat.mul_lt_mul_of_pos_right hBase hVAllPos
    _ ≤ W * (X * Y * Z * (W * (W ^ 2 * X) * (W ^ 4 * X ^ 2 * Y))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.mul_le_mul hR hS) hT))
    _ = W ^ 8 * (X ^ 4 * Y ^ 2 * Z) := by ring
    _ ≤ 11 ^ (8 * L) * 2 ^ (4 * (a + b + c)) := by
      dsimp only [W]
      rw [← pow_mul (11 : ℕ) L 8, Nat.mul_comm L 8]
      exact Nat.mul_le_mul_left _ hWeight

#print axioms three_direct_nonseeds_eleven_power_lt_sorted

private theorem three_direct_nonseeds_eleven_power_lt_of_cut
    {e r s t a b c j k l A D F J C L : ℕ}
    (he : 1 ≤ e) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F) (hJ : 0 < J)
    (hCap : A * D * F * J ≤ C) (hCut : 244 * C + 123 < 11 ^ L)
    (hRaw : 244 * A * r * s * t = 11 ^ e + 123)
    (hR : r + 1 = 2 ^ a * 11 ^ j * D)
    (hS : s + 1 = 2 ^ b * 11 ^ k * F)
    (hT : t + 1 = 2 ^ c * 11 ^ l * J) :
    (11 : ℕ) ^ e < 11 ^ (8 * L) * 2 ^ (4 * (a + b + c)) := by
  have hOrdered {r' s' t' a' b' c' j' k' l' D' F' J' : ℕ}
      (hr' : 0 < r') (hs' : 0 < s') (ht' : 0 < t')
      (hD' : 0 < D') (hF' : 0 < F') (hJ' : 0 < J')
      (hCap' : A * D' * F' * J' ≤ C)
      (hRaw' : 244 * A * r' * s' * t' = 11 ^ e + 123)
      (hR' : r' + 1 = 2 ^ a' * 11 ^ j' * D')
      (hS' : s' + 1 = 2 ^ b' * 11 ^ k' * F')
      (hT' : t' + 1 = 2 ^ c' * 11 ^ l' * J')
      (hjk' : j' ≤ k') (hkl' : k' ≤ l') (hSum : a' + b' + c' = a + b + c) :
      (11 : ℕ) ^ e < 11 ^ (8 * L) * 2 ^ (4 * (a + b + c)) := by
    simpa only [hSum] using
      three_direct_nonseeds_eleven_power_lt_sorted
        he hr' hs' ht' hA hD' hF' hJ' hCap' hCut hRaw' hR' hS' hT' hjk' hkl'
  by_cases hjk : j ≤ k
  · by_cases hkl : k ≤ l
    · exact hOrdered hr hs ht hD hF hJ hCap hRaw hR hS hT hjk hkl rfl
    · by_cases hjl : j ≤ l
      · exact hOrdered hr ht hs hD hJ hF
          (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hCap)
          (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hRaw)
          hR hT hS hjl (by omega) (by omega)
      · exact hOrdered ht hr hs hJ hD hF
          (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hCap)
          (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hRaw)
          hT hR hS (by omega) hjk (by omega)
  · by_cases hjl : j ≤ l
    · exact hOrdered hs hr ht hF hD hJ
        (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hCap)
        (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hRaw)
        hS hR hT (by omega) hjl (by omega)
    · by_cases hkl : k ≤ l
      · exact hOrdered hs ht hr hF hJ hD
          (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hCap)
          (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hRaw)
          hS hT hR hkl (by omega) (by omega)
      · exact hOrdered ht hs hr hJ hF hD
          (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hCap)
          (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hRaw)
          hT hS hR (by omega) (by omega) (by omega)

private theorem eleven_power_coefficient_cut : 244 * (10 : ℕ) ^ 508 + 123 < 11 ^ 491 := by
  decide +kernel

/-- The three direct successors bound the 11 seed in terms of their binary weights. -/
theorem three_direct_nonseeds_eleven_power_lt
    {e r s t a b c j k l A D F J : ℕ}
    (he : 1 ≤ e) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F) (hJ : 0 < J)
    (hCap : A * D * F * J ≤ 10 ^ 508)
    (hRaw : 244 * A * r * s * t = 11 ^ e + 123)
    (hR : r + 1 = 2 ^ a * 11 ^ j * D)
    (hS : s + 1 = 2 ^ b * 11 ^ k * F)
    (hT : t + 1 = 2 ^ c * 11 ^ l * J) :
    (11 : ℕ) ^ e < 11 ^ 3928 * 2 ^ (4 * (a + b + c)) := by
  simpa only [show 8 * 491 = 3928 by decide] using
    three_direct_nonseeds_eleven_power_lt_of_cut he hr hs ht hA hD hF hJ
      hCap eleven_power_coefficient_cut hRaw hR hS hT

#print axioms three_direct_nonseeds_eleven_power_lt

end OMA.Erdos1052Z11NineThreeNonseedElevenPower
