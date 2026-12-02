import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NineElevenChainArithmetic

set_option Elab.async false
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 6000

private theorem two_step_eleven_chain_bounds {e a b j k A D F r s C L : ℕ}
    (he : 1 ≤ e) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F) (hr : 0 < r) (hs : 0 < s)
    (hCap : A * D * F ≤ C) (hCut : 488 * C + 123 < L)
    (hRaw : 244 * A * r = 11 ^ e + 123)
    (hR : r + 1 = 2 ^ a * 11 ^ j * D * s)
    (hS : s + 1 = 2 ^ b * 11 ^ k * F) :
    (11 : ℕ) ^ e < L ^ 3 * 2 ^ (2 * a + b) ∧
      ∃ M : ℕ, 0 < M ∧ M < L ^ 2 * 2 ^ a ∧ 2 ^ b ∣ 11 ^ e + M := by
  let X : ℕ := 2 ^ a
  let Y : ℕ := 2 ^ b
  let R : ℕ := 11 ^ j
  let S : ℕ := 11 ^ k
  let U : ℕ := X * R * D
  let V : ℕ := Y * S * F
  change r + 1 = U * s at hR
  change s + 1 = V at hS
  have hUPos : 0 < U := by dsimp only [U, X, R]; positivity
  have hVPos : 0 < V := by dsimp only [V, Y, S]; positivity
  have hUSize : U ≤ r + 1 := calc
    U ≤ U * s := Nat.le_mul_of_pos_right _ hs
    _ = r + 1 := hR.symm
  have hUV : U * V = r + 1 + U := by
    rw [← hS, Nat.mul_add, mul_one, ← hR]
  have hRawR : 244 * r ≤ 11 ^ e + 123 := calc
    244 * r ≤ 244 * A * r := Nat.mul_le_mul_right r
      (Nat.le_mul_of_pos_right _ hA)
    _ = 11 ^ e + 123 := hRaw
  have hEleven : 11 ≤ (11 : ℕ) ^ e :=
    (pow_one 11).symm.le.trans (Nat.pow_le_pow_right (by decide) he)
  have hR4 : 4 * r ≤ 11 ^ e := by
    refine Nat.le_of_mul_le_mul_left (c := 244) ?_ (by decide)
    calc
      244 * (4 * r) = 4 * (244 * r) := by ac_rfl
      _ ≤ 4 * (11 ^ e + 123) := Nat.mul_le_mul_left _ hRawR
      _ ≤ 244 * 11 ^ e := by omega
  have hUVSize : U * V ≤ 11 ^ e := calc
    _ = r + 1 + U := hUV
    _ ≤ 4 * r := by omega
    _ ≤ 11 ^ e := hR4
  have hRDvd : R ∣ U := ⟨X * D, by dsimp only [U]; ac_rfl⟩
  have hSDvd : S ∣ V := ⟨Y * F, by dsimp only [V]; ac_rfl⟩
  have hUVDvd : (11 : ℕ) ^ (j + k) ∣ U * V := by
    rw [pow_add]
    exact Nat.mul_dvd_mul hRDvd hSDvd
  have hSum : j + k ≤ e :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
      ((Nat.le_of_dvd (Nat.mul_pos hUPos hVPos) hUVDvd).trans hUVSize)
  have hSumDvd : (11 : ℕ) ^ (j + k) ∣ 11 ^ e := pow_dvd_pow 11 hSum
  let M := 123 + 244 * A * (U + 1)
  have hMPos : 0 < M := by dsimp only [M]; omega
  have hCorrection : 244 * A * (U * V) = 11 ^ e + M := by
    calc
      _ = 244 * A * r + 244 * A * (U + 1) := by rw [hUV]; ring
      _ = _ := by rw [hRaw]; dsimp only [M]; ac_rfl
  have hMDvd : (11 : ℕ) ^ (j + k) ∣ M := by
    apply (Nat.dvd_add_iff_right hSumDvd).mpr
    rw [← hCorrection]
    exact hUVDvd.trans (dvd_mul_left _ _)
  have hConstDvd : R ∣ 244 * A + 123 := by
    have hDvdPower : R ∣ (11 : ℕ) ^ e := pow_dvd_pow 11 (by omega : j ≤ e)
    apply (Nat.dvd_add_iff_right hDvdPower).mpr
    have hEq : 244 * A * (U * s) = 11 ^ e + (244 * A + 123) := by
      rw [← hR, Nat.mul_add, mul_one, hRaw]
      ac_rfl
    rw [← hEq]
    exact hRDvd.trans ((dvd_mul_right U s).trans (dvd_mul_left _ _))
  have hAD : A * D ≤ C := (Nat.le_mul_of_pos_right _ hF).trans hCap
  have hALe : A ≤ C := (Nat.le_mul_of_pos_right _ hD).trans hAD
  have hRCut : R ≤ L := calc
    _ ≤ 244 * A + 123 := Nat.le_of_dvd (by positivity) hConstDvd
    _ ≤ 488 * C + 123 := Nat.add_le_add_right
      ((Nat.mul_le_mul_left 244 hALe).trans (Nat.mul_le_mul_right C (by decide))) _
    _ ≤ L := hCut.le
  have hMLt : M < L * (X * R) := by
    have hXRPos : 0 < X * R := by dsimp only [X, R]; positivity
    calc
      M = 244 * A * (U + 1) + 123 := by dsimp only [M]; ac_rfl
      _ ≤ 244 * A * (2 * U) + 123 := Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (by omega)) _
      _ = 488 * (A * D) * (X * R) + 123 := by dsimp only [U]; ring
      _ ≤ 488 * C * (X * R) + 123 := Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hAD)) _
      _ ≤ (488 * C + 123) * (X * R) := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hXRPos) _
      _ < L * (X * R) := Nat.mul_lt_mul_of_pos_right hCut hXRPos
  have hSCut : S ≤ L * X := by
    apply Nat.le_of_lt
    apply Nat.lt_of_mul_lt_mul_left (a := R)
    calc
      R * S = (11 : ℕ) ^ (j + k) := (pow_add 11 j k).symm
      _ ≤ M := Nat.le_of_dvd hMPos hMDvd
      _ < L * (X * R) := hMLt
      _ = R * (L * X) := by ac_rfl
  refine ⟨?_, ⟨M, hMPos, ?_, ?_⟩⟩
  · have hBase : 244 * C ≤ L := calc
      _ ≤ 488 * C := Nat.mul_le_mul_right C (by decide)
      _ ≤ 488 * C + 123 := Nat.le_add_right _ _
      _ ≤ L := hCut.le
    calc
      (11 : ℕ) ^ e < 244 * A * (U * V) := by
        rw [hCorrection]
        exact Nat.lt_add_of_pos_right hMPos
      _ = 244 * (A * D * F) * (X * Y * (R * S)) := by dsimp only [U, V]; ac_rfl
      _ ≤ (244 * C) * (X * Y * (R * S)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCap)
      _ ≤ L * (X * Y * (L * (L * X))) :=
        Nat.mul_le_mul hBase (Nat.mul_le_mul_left _ (Nat.mul_le_mul hRCut hSCut))
      _ = L ^ 3 * (X ^ 2 * Y) := by ring
      _ = L ^ 3 * 2 ^ (2 * a + b) := by
        dsimp only [X, Y]
        rw [← pow_mul (2 : ℕ) a 2, ← pow_add, Nat.mul_comm a 2]
  · calc
      M < L * (X * R) := hMLt
      _ ≤ L * (X * L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hRCut)
      _ = L ^ 2 * 2 ^ a := by change _ = L ^ 2 * X; ring
  · rw [← hCorrection]
    have hYdvd : Y ∣ V := ⟨S * F, by dsimp only [V]; ac_rfl⟩
    exact hYdvd.trans ((dvd_mul_left V U).trans (dvd_mul_left _ _))

private theorem chain_coefficient_cut : 488 * (10 : ℕ) ^ 508 + 123 < 11 ^ 491 := by
  decide +kernel

private theorem chain_correction_cut : ((11 : ℕ) ^ 491) ^ 2 * 2 ^ 1712 < 2 ^ 5110 := by
  decide +kernel

/-- Bounds on the 11 seed and the positive correction for two consecutive successors. -/
theorem two_step_eleven_chain_arithmetic {e a b j k A D F r s : ℕ}
    (he : 1 ≤ e) (ha : a ≤ 1712) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hr : 0 < r) (hs : 0 < s) (hCap : A * D * F ≤ 10 ^ 508)
    (hRaw : 244 * A * r = 11 ^ e + 123)
    (hR : r + 1 = 2 ^ a * 11 ^ j * D * s)
    (hS : s + 1 = 2 ^ b * 11 ^ k * F) :
    (11 : ℕ) ^ e < 11 ^ 1473 * 2 ^ (2 * a + b) ∧
      ∃ M : ℕ, 0 < M ∧ M < 2 ^ 5110 ∧ 2 ^ b ∣ 11 ^ e + M := by
  obtain ⟨hPower, M, hMPos, hMSize, hMDvd⟩ :=
    two_step_eleven_chain_bounds he hA hD hF hr hs hCap chain_coefficient_cut hRaw hR hS
  refine ⟨?_, ⟨M, hMPos, ?_, hMDvd⟩⟩
  · simpa only [← pow_mul (11 : ℕ) 491 3, show 491 * 3 = 1473 by decide] using hPower
  · exact hMSize.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two ha))
      |>.trans chain_correction_cut

#print axioms two_step_eleven_chain_arithmetic

end OMA.Erdos1052Z11NineElevenChainArithmetic
