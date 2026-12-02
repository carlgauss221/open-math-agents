import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Erdos1052Z11SophieCofactorWeightObstruction
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoElevenOccupiedPairCost

open private square_of_distance from Erdos1052Z11SophieCofactorWeightObstruction

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 6000

/-- The unnormalized Sophie factor, with `true` denoting the plus sign. -/
def occupiedSophieRaw (u : ℕ) (sign : Bool) : ℕ :=
  if sign then 2 ^ u + 2 ^ ((u + 1) / 2) + 1 else 2 ^ u + 1 - 2 ^ ((u + 1) / 2)

/-- The factor of five removed when normalizing a Sophie factor. -/
def occupiedSophieNormalizer (u : ℕ) (sign : Bool) : ℕ :=
  if occupiedSophieRaw u sign % 5 = 0 then 5 else 1

private def signedQuadratic (sign : Bool) (R t : ℕ) : Prop :=
  if sign then R = 2 * t ^ 2 + 2 * t + 1 else R + 2 * t = 2 * t ^ 2 + 1

/-- Reducing the Sophie polynomial modulo its supplier bounds the latter
in terms of the low-valuation coefficients. -/
private theorem supplier_quadratic_bound {R x M H U W : ℕ} (sign : Bool)
    (hM : 4 ≤ M) (hH : 0 < H) (hU : 2 ≤ U) (hUW : U ≤ W)
    (hX : x + (U + 1) = M * W) (hDiv : x ∣ R)
    (hR : signedQuadratic sign R (H * M)) :
    M ≤ 23 * H ^ 2 * U ∨ M ≤ 10 * W := by
  let C := H * (U + 1)
  have hC : 0 < C := Nat.mul_pos hH (Nat.succ_pos _)
  have hW : 0 < W := by omega
  have hMod : M * W ≡ U + 1 [MOD x] := by
    rw [← hX]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl x)).add_right (U + 1)
  have hSquare : 2 * H ^ 2 * (M * W) ^ 2 ≡ 2 * C ^ 2 [MOD x] := by
    dsimp only [C]
    rw [show 2 * (H * (U + 1)) ^ 2 = 2 * H ^ 2 * (U + 1) ^ 2 by rw [mul_pow]; ring]
    exact (hMod.pow 2).mul_left (2 * H ^ 2)
  have hLinear : 2 * H * (M * W) * W ≡ 2 * C * W [MOD x] := by
    dsimp only [C]
    rw [← Nat.mul_assoc 2 H (U + 1)]
    exact (hMod.mul_left (2 * H)).mul_right W
  have hZero : R * W ^ 2 ≡ 0 [MOD x] := by
    simpa only [zero_mul] using (Nat.modEq_zero_iff_dvd.mpr hDiv).mul_right (W ^ 2)
  have hSmall : ∃ t ≤ C + W, x ∣ t ^ 2 + C ^ 2 := by
    cases sign
    · have hPoly := hZero.add hLinear
      have hLeft : R * W ^ 2 + 2 * H * (M * W) * W =
          2 * H ^ 2 * (M * W) ^ 2 + W ^ 2 := calc
        _ = (R + 2 * (H * M)) * W ^ 2 := by ring
        _ = _ := by rw [show R + 2 * (H * M) = 2 * (H * M) ^ 2 + 1 from hR]; ring
      rw [hLeft, zero_add] at hPoly
      have hRem := (hSquare.add_right (W ^ 2)).symm.trans hPoly
      obtain ⟨t, ht, htEq⟩ := square_of_distance (l := W) (b := C)
      refine ⟨t, by omega, Nat.modEq_zero_iff_dvd.mp ?_⟩
      apply Nat.ModEq.add_right_cancel' (2 * C * W)
      rw [show (t ^ 2 + C ^ 2) + 2 * C * W = 2 * C ^ 2 + W ^ 2 by omega, zero_add]
      exact hRem
    · have hPoly := (hSquare.add hLinear).add_right (W ^ 2)
      have hLeft : 2 * H ^ 2 * (M * W) ^ 2 + 2 * H * (M * W) * W + W ^ 2 =
          R * W ^ 2 := by
        rw [show R = 2 * (H * M) ^ 2 + 2 * (H * M) + 1 from hR]
        ring
      rw [hLeft, show 2 * C ^ 2 + 2 * C * W + W ^ 2 = (C + W) ^ 2 + C ^ 2 by ring] at hPoly
      exact ⟨C + W, le_rfl, Nat.modEq_zero_iff_dvd.mp (hPoly.symm.trans hZero)⟩
  obtain ⟨t, ht, htDiv⟩ := hSmall
  have hTPos : 0 < t ^ 2 + C ^ 2 := by positivity
  have hXLe := Nat.le_of_dvd hTPos htDiv
  have hDouble : M * W ≤ 2 * x := by
    have hScale : 4 * W ≤ M * W := Nat.mul_le_mul_right W hM
    omega
  rcases le_or_gt W C with hWC | hCW
  · left
    have hXSq : x ≤ 5 * C ^ 2 := calc
      _ ≤ t ^ 2 + C ^ 2 := hXLe
      _ ≤ (2 * C) ^ 2 + C ^ 2 := Nat.add_le_add_right
        (Nat.pow_le_pow_left (by omega : t ≤ 2 * C) 2) _
      _ = _ := by ring
    have hCLe : 2 * C ≤ 3 * H * U := by
      dsimp only [C]
      calc
        2 * (H * (U + 1)) = H * (2 * (U + 1)) := by ring
        _ ≤ H * (3 * U) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have hCSq : 4 * C ^ 2 ≤ 9 * H ^ 2 * U ^ 2 := by
      calc
        4 * C ^ 2 = (2 * C) ^ 2 := by ring
        _ ≤ (3 * H * U) ^ 2 := Nat.pow_le_pow_left hCLe 2
        _ = _ := by ring
    have hMWSq : M * W ≤ 23 * H ^ 2 * U ^ 2 := by
      have hScale : 20 * C ^ 2 ≤ 45 * (H ^ 2 * U ^ 2) := calc
        _ = 5 * (4 * C ^ 2) := by ring
        _ ≤ 5 * (9 * H ^ 2 * U ^ 2) := Nat.mul_le_mul_left _ hCSq
        _ = _ := by ring
      rw [show 23 * H ^ 2 * U ^ 2 = 23 * (H ^ 2 * U ^ 2) by ring]
      omega
    exact Nat.le_of_mul_le_mul_right
      (hMWSq.trans (calc
        23 * H ^ 2 * U ^ 2 = (23 * H ^ 2 * U) * U := by ring
        _ ≤ (23 * H ^ 2 * U) * W := Nat.mul_le_mul_left _ hUW)) hW
  · right
    have hXSq : x ≤ 5 * W ^ 2 := calc
      _ ≤ t ^ 2 + C ^ 2 := hXLe
      _ ≤ (2 * W) ^ 2 + W ^ 2 := Nat.add_le_add
        (Nat.pow_le_pow_left (by omega : t ≤ 2 * W) 2)
        (Nat.pow_le_pow_left hCW.le 2)
      _ = _ := by ring
    apply Nat.le_of_mul_le_mul_right (c := W) _ hW
    calc
      M * W ≤ 2 * x := hDouble
      _ ≤ 2 * (5 * W ^ 2) := Nat.mul_le_mul_left _ hXSq
      _ = (10 * W) * W := by ring

private theorem supplier_binary_weight_le {R x h v U W V P J : ℕ} (sign : Bool)
    (hV : 1 ≤ V) (hVh : V < h) (hv : v ≤ h + 5)
    (hU : 2 ≤ U) (hUW : U ≤ W) (hX : x + (U + 1) = 2 ^ v * W)
    (hR : signedQuadratic sign R (2 ^ h)) (hDiv : x ∣ R)
    (hUCap : U ≤ 2 * 11 ^ 3 * P) (hWCap : W ≤ 2 * 11 ^ J * P)
    (hFirst : 46 * 2 ^ (2 * h) * 11 ^ 3 * P < 2 ^ (3 * (V + 1)))
    (hSecond : 20 * 11 ^ J * P < 2 ^ (V + 1))
    (hTruncated : 640 * 11 ^ J * P < 2 ^ h) :
    v ≤ V := by
  by_contra! hvV
  let t := min h v
  have htH : t ≤ h := min_le_left _ _
  have htV : t ≤ v := min_le_right _ _
  have ht : V < t := lt_min hVh hvV
  let W' := 2 ^ (v - t) * W
  let H := (2 : ℕ) ^ (h - t)
  have htPow : (2 : ℕ) ^ t * 2 ^ (v - t) = 2 ^ v := by
    rw [← pow_add, Nat.add_sub_of_le htV]
  have hHPow : H * (2 : ℕ) ^ t = 2 ^ h := by
    rw [show H = (2 : ℕ) ^ (h - t) by rfl, ← pow_add, Nat.sub_add_cancel htH]
  have hMW : x + (U + 1) = (2 : ℕ) ^ t * W' := by
    dsimp only [W']
    rw [← Nat.mul_assoc, htPow, hX]
  have hUW' : U ≤ W' := hUW.trans (Nat.le_mul_of_pos_left _ (show 0 < (2 : ℕ) ^ (v - t) by positivity))
  have hM : 4 ≤ (2 : ℕ) ^ t :=
    Nat.pow_le_pow_right Nat.zero_lt_two (show 2 ≤ t by omega)
  have hQuadratic : signedQuadratic sign R (H * 2 ^ t) := hHPow.symm ▸ hR
  rcases supplier_quadratic_bound sign hM (show 0 < H by dsimp only [H]; positivity)
    hU hUW' hMW hDiv hQuadratic with hFirstCase | hSecondCase
  · have hLimit : (2 : ℕ) ^ (3 * t) ≤ 46 * 2 ^ (2 * h) * 11 ^ 3 * P := calc
      _ = (2 : ℕ) ^ t * ((2 : ℕ) ^ t) ^ 2 := by
        rw [← pow_mul, ← pow_add, show t + t * 2 = 3 * t by omega]
      _ ≤ (23 * H ^ 2 * U) * ((2 : ℕ) ^ t) ^ 2 :=
        Nat.mul_le_mul_right _ hFirstCase
      _ = 23 * ((2 : ℕ) ^ h) ^ 2 * U := by rw [← hHPow, mul_pow]; ring
      _ = 23 * (2 : ℕ) ^ (2 * h) * U := by rw [← pow_mul, Nat.mul_comm h 2]
      _ ≤ 23 * (2 : ℕ) ^ (2 * h) * (2 * 11 ^ 3 * P) := Nat.mul_le_mul_left _ hUCap
      _ = _ := by ring
    exact (hFirst.not_ge ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (show 3 * (V + 1) ≤ 3 * t by omega)).trans hLimit))
  · rcases le_or_gt v h with hvh | hhv
    · have htEq : t = v := min_eq_right hvh
      have hW'Eq : W' = W := by simp [W', htEq]
      have hLimit : (2 : ℕ) ^ t ≤ 20 * 11 ^ J * P := calc
        _ ≤ 10 * W' := hSecondCase
        _ = 10 * W := by rw [hW'Eq]
        _ ≤ 10 * (2 * 11 ^ J * P) := Nat.mul_le_mul_left _ hWCap
        _ = _ := by ring
      exact hSecond.not_ge ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show V + 1 ≤ t by omega)).trans hLimit)
    · have htEq : t = h := min_eq_left hhv.le
      have hPow : (2 : ℕ) ^ (v - t) ≤ 32 :=
        Nat.pow_le_pow_right Nat.zero_lt_two (show v - t ≤ 5 by omega)
      have hLimit : (2 : ℕ) ^ h ≤ 640 * 11 ^ J * P := calc
        _ = (2 : ℕ) ^ t := by rw [htEq]
        _ ≤ 10 * W' := hSecondCase
        _ ≤ 10 * (32 * (2 * 11 ^ J * P)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hPow hWCap)
        _ = _ := by ring
      exact hTruncated.not_ge hLimit

private theorem no_positive_correction {R k C : ℕ}
    (hC : 0 < C) (hGap : R % k + C < k) (hDiv : k ∣ R + C) : False := by
  have hCongruence := (Nat.mod_modEq R k).add_right C
  have hZero := hCongruence.trans (Nat.modEq_zero_iff_dvd.mpr hDiv)
  have hRem : (R % k + C) % k = 0 := by simpa only [Nat.ModEq, Nat.zero_mod] using hZero
  rw [Nat.mod_eq_of_lt hGap] at hRem
  omega

/-- Residue and size bounds certifying a cofactor cost for an occupied pair. -/
structure PairMargins (budget h R c L D K V : ℕ) (sign : Bool) : Prop where
  normalizedPositive : 0 < c
  quadratic : signedQuadratic sign R (2 ^ h)
  smallL : 4 ≤ L
  smallV : 1 ≤ V
  lowerV : V < h
  lowSupplier : R % 11 ^ L + 2 * c * 11 ^ 3 * budget < 11 ^ L
  lowOther : c * (2 * 11 ^ 3 * budget + 1) < R % 11 ^ L
  lowChild : R % 11 ^ D + c * (2 * 11 ^ 3 + 1) * 2 * 11 ^ (L - 1) * budget < 11 ^ D
  smallPair : 4 * c * 2 ^ (h + 5) * 11 ^ (L + D + 1) * budget < R
  binaryFirst : 46 * 2 ^ (2 * h) * 11 ^ 3 * budget < 2 ^ (3 * (V + 1))
  binarySecond : 20 * 11 ^ (L + 2) * budget < 2 ^ (V + 1)
  binaryTruncated : 640 * 11 ^ (L + 2) * budget < 2 ^ h
  companionHigh : 4 * c * 2 ^ V * 11 ^ (L + 1 + K) * budget < R
  companionGap : R % 11 ^ K + 2 * c * 2 ^ V * 11 ^ (L + 2) * budget < 11 ^ K

/-- Either the idle factor and the supplier have bounded eleven weights, or a
low-weight supplier and child force an impossible companion residue. -/
theorem occupied_sophie_pair_cost_of_margins
    {budget h R c L D K V x q s A B F a b d v : ℕ} (sign : Bool)
    (hMargins : PairMargins budget h R c L D K V sign)
    (hSeed : c * (x * q) = R) (hA : 0 < A) (hB : 0 < B) (hF : 0 < F)
    (hX : x + 1 = 2 * 11 ^ a * A * s) (hQ : q + 1 = 2 * 11 ^ b * B)
    (hS : s + 1 = 2 ^ v * 11 ^ d * F) (hv : v ≤ h + 5) (hLow : a ≤ 3 ∨ b ≤ 3) :
    budget < A * B * F := by
  by_contra! hBudget
  have hC := hMargins.normalizedPositive
  have hL := hMargins.smallL
  have hR : 0 < R := (Nat.zero_le _).trans_lt hMargins.smallPair
  have hQPos : 0 < q := Nat.pos_of_ne_zero fun hq => by
    have hPos := hSeed.symm ▸ hR
    simp only [hq, mul_zero, Nat.lt_irrefl] at hPos
  have hAB : A * B ≤ budget := (Nat.le_mul_of_pos_right _ hF).trans hBudget
  have hA' : A ≤ budget := (Nat.le_mul_of_pos_right _ hB).trans hAB
  have hB' : B ≤ budget := (Nat.le_mul_of_pos_left _ hA).trans hAB
  have hAF : A * F ≤ budget := calc
    _ ≤ (A * F) * B := Nat.le_mul_of_pos_right _ hB
    _ = A * B * F := by ac_rfl
    _ ≤ _ := hBudget
  let U := 2 * 11 ^ a * A
  change x + 1 = U * s at hX
  let W := U * 11 ^ d * F
  have hU : 2 ≤ U := by
    calc
      (2 : ℕ) = 2 * 1 * 1 := by decide
      _ ≤ 2 * 11 ^ a * A := Nat.mul_le_mul
        (Nat.mul_le_mul_left 2 (show 1 ≤ (11 : ℕ) ^ a from Nat.pow_pos (by decide))) hA
  have hUW : U ≤ W := calc
    _ = U * 1 := by rw [mul_one]
    _ ≤ U * (11 ^ d * F) := Nat.mul_le_mul_left _ (show 0 < (11 : ℕ) ^ d * F by positivity)
    _ = W := by dsimp only [W]; ring
  have hXSum : x + (U + 1) = U * (s + 1) := calc
    _ = (x + 1) + U := by ac_rfl
    _ = U * s + U := by rw [hX]
    _ = _ := by ring
  have hXWeight : x + (U + 1) = 2 ^ v * W := by rw [hXSum, hS]; dsimp only [W]; ring
  have hXPow (j : ℕ) (hj : j ≤ a) : (11 : ℕ) ^ j ∣ x + 1 :=
    (pow_dvd_pow 11 hj).trans ⟨2 * A * s, by rw [hX]; dsimp only [U]; ring⟩
  have hQPow (j : ℕ) (hj : j ≤ b) : (11 : ℕ) ^ j ∣ q + 1 :=
    (pow_dvd_pow 11 hj).trans ⟨2 * B, by rw [hQ]; ring⟩
  have hSPow (j : ℕ) (hj : j ≤ d) : (11 : ℕ) ^ j ∣ s + 1 :=
    (pow_dvd_pow 11 hj).trans ⟨2 ^ v * F, by rw [hS]; ring⟩
  have hFromX (j : ℕ) (hj : j ≤ a) : (11 : ℕ) ^ j ∣ R + c * q := by
    rw [show R + c * q = (c * q) * (x + 1) by rw [← hSeed]; ring]
    exact (hXPow j hj).mul_left _
  have hFromQ (j : ℕ) (hj : j ≤ b) : (11 : ℕ) ^ j ∣ R + c * x := by
    rw [show R + c * x = (c * x) * (q + 1) by rw [← hSeed]; ring]
    exact (hQPow j hj).mul_left _
  have hFromS (j : ℕ) (hj : j ≤ d) : (11 : ℕ) ^ j ∣ R + c * (U + 1) * q := by
    have hEq : R + c * (U + 1) * q = c * U * q * (s + 1) := calc
      _ = c * q * (x + (U + 1)) := by rw [← hSeed]; ring
      _ = _ := by rw [hXSum]; ring
    rw [hEq]
    exact (hSPow j hj).mul_left _
  have hSize {v' j : ℕ} (hv' : v ≤ v') (hj : a + b + d ≤ j) :
      R ≤ 4 * c * 2 ^ v' * 11 ^ j * budget := calc
    _ = c * (x * q) := hSeed.symm
    _ ≤ c * ((x + (U + 1)) * (q + 1)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_succ _))
    _ = 4 * c * 2 ^ v * 11 ^ (a + b + d) * (A * B * F) := by
      rw [hXWeight, hQ, pow_add 11 (a + b) d, pow_add 11 a b]
      dsimp only [W, U]
      ring
    _ ≤ 4 * c * 2 ^ v' * 11 ^ j * budget :=
      Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hv'))
        (Nat.pow_le_pow_right (by decide) hj)) hBudget
  have hNoSmallPair (hs : a ≤ 3 ∧ b < L ∨ a < L ∧ b ≤ 3) : False := by
    have hABSmall : a + b ≤ L + 2 := hs.elim (by omega) (by omega)
    have hBSmall : b ≤ L - 1 := hs.elim (by omega) (by omega)
    have hCBound : c * (U + 1) * q ≤
        c * (2 * 11 ^ 3 + 1) * 2 * 11 ^ (L - 1) * budget := calc
      _ ≤ c * (U + 1) * (q + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ = c * (4 * 11 ^ (a + b) * (A * B) + 2 * 11 ^ b * B) := by
        rw [hQ, pow_add 11 a b]
        dsimp only [U]
        ring
      _ ≤ c * (4 * 11 ^ (L + 2) * budget + 2 * 11 ^ (L - 1) * budget) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hABSmall)) hAB)
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hBSmall)) hB'))
      _ = _ := by
        rw [show L + 2 = 3 + (L - 1) by omega, pow_add 11 3 (L - 1)]
        ring
    have hD : d < D := by
      by_contra! hD
      exact no_positive_correction (by positivity)
        ((Nat.add_le_add_left hCBound _).trans_lt hMargins.lowChild) (hFromS D hD)
    exact hMargins.smallPair.not_ge (hSize hv (by omega))
  have hUCapped (ha : a ≤ 3) : U ≤ 2 * 11 ^ 3 * budget := Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha)) hA'
  rcases hLow with ha | hb
  · have hBD : b < L ∨ d < L := by
      by_contra! hBD
      have hFromS := Nat.modEq_zero_iff_dvd.mpr (hFromS L hBD.2)
      have hQZero : c * (U + 1) + c * (U + 1) * q ≡ 0 [MOD 11 ^ L] := by
        apply Nat.modEq_zero_iff_dvd.mpr
        rw [show c * (U + 1) + c * (U + 1) * q = (c * (U + 1)) * (q + 1) by ring]
        exact (hQPow L hBD.1).mul_left _
      have hCongr : R ≡ c * (U + 1) [MOD 11 ^ L] :=
        Nat.ModEq.add_right_cancel' (c * (U + 1) * q) (hFromS.trans hQZero.symm)
      have hResidue : R % (11 : ℕ) ^ L ≤ c * (2 * 11 ^ 3 * budget + 1) := calc
        _ = (c * (U + 1)) % (11 : ℕ) ^ L := hCongr
        _ ≤ c * (U + 1) := Nat.mod_le _ _
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (hUCapped ha) 1)
      exact hMargins.lowOther.not_ge hResidue
    rcases hBD with hBSmall | hDSmall
    · exact hNoSmallPair (Or.inl ⟨ha, hBSmall⟩)
    · have hWCap : W ≤ 2 * 11 ^ (L + 2) * budget := calc
        _ = 2 * 11 ^ (a + d) * (A * F) := by dsimp only [W, U]; rw [pow_add]; ring
        _ ≤ _ := Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) hAF
      have hxR : x ∣ R := hSeed ▸ ⟨c * q, by ring⟩
      have hV := supplier_binary_weight_le sign hMargins.smallV hMargins.lowerV hv hU hUW
        hXWeight hMargins.quadratic hxR (hUCapped ha) hWCap
        hMargins.binaryFirst hMargins.binarySecond hMargins.binaryTruncated
      have hK : K ≤ b := by
        by_contra! hk
        exact hMargins.companionHigh.not_ge (hSize hV (by omega))
      have hCorrection : c * x ≤ 2 * c * 2 ^ V * 11 ^ (L + 2) * budget := calc
        _ ≤ c * (x + (U + 1)) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        _ = c * (2 ^ v * W) := by rw [hXWeight]
        _ ≤ c * (2 ^ V * (2 * 11 ^ (L + 2) * budget)) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hV) hWCap)
        _ = _ := by ring
      have hxPos : 0 < x := Nat.pos_of_ne_zero fun hx => by
        have hPos := hSeed.symm ▸ hR
        simp only [hx, zero_mul, mul_zero, Nat.lt_irrefl] at hPos
      exact no_positive_correction (by positivity)
        ((Nat.add_le_add_left hCorrection _).trans_lt hMargins.companionGap) (hFromQ K hK)
  · have hAL : a < L := by
      by_contra! hAL
      have hCorrection : c * q ≤ 2 * c * 11 ^ 3 * budget := calc
        _ ≤ c * (q + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        _ = c * (2 * 11 ^ b * B) := by rw [hQ]
        _ ≤ c * (2 * 11 ^ 3 * budget) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb)) hB')
        _ = _ := by ring
      exact no_positive_correction (by positivity)
        ((Nat.add_le_add_left hCorrection _).trans_lt hMargins.lowSupplier) (hFromX L hAL)
    exact hNoSmallPair (Or.inr ⟨hAL, hb⟩)

private theorem margins2657Minus :
    PairMargins (2 ^ 172) 1328 (occupiedSophieRaw 2657 false) (occupiedSophieNormalizer 2657 false)
      54 107 389 947 false := by
  constructor <;> (try unfold signedQuadratic) <;> decide +kernel

private theorem margins2657Plus :
    PairMargins (2 ^ 172) 1328 (occupiedSophieRaw 2657 true) (occupiedSophieNormalizer 2657 true)
      55 109 387 947 true := by
  constructor <;> (try unfold signedQuadratic) <;> decide +kernel

private theorem margins2659Minus :
    PairMargins (2 ^ 172) 1329 (occupiedSophieRaw 2659 false) (occupiedSophieNormalizer 2659 false)
      55 111 387 948 false := by
  constructor <;> (try unfold signedQuadratic) <;> decide +kernel

private theorem margins2659Plus :
    PairMargins (2 ^ 172) 1329 (occupiedSophieRaw 2659 true) (occupiedSophieNormalizer 2659 true)
      54 107 389 948 true := by
  constructor <;> (try unfold signedQuadratic) <;> decide +kernel

private theorem margins2699Minus :
    PairMargins (2 ^ 172) 1349 (occupiedSophieRaw 2699 false) (occupiedSophieNormalizer 2699 false)
      55 109 395 961 false := by
  constructor <;> (try unfold signedQuadratic) <;> decide +kernel

private theorem margins2699Plus :
    PairMargins (2 ^ 172) 1349 (occupiedSophieRaw 2699 true) (occupiedSophieNormalizer 2699 true)
      54 107 397 961 true := by
  constructor <;> (try unfold signedQuadratic) <;> decide +kernel

/-- In the six remaining Sophie blocks, the occupied pair and its terminal
child spend more than 172 bits of the joint ordinary-cofactor budget. -/
theorem occupied_sophie_pair_cost {u x q s A B F a b d v : ℕ} (sign : Bool)
    (hu : u = 2657 ∨ u = 2659 ∨ u = 2699)
    (hSeed : occupiedSophieNormalizer u sign * (x * q) = occupiedSophieRaw u sign)
    (hA : 0 < A) (hB : 0 < B) (hF : 0 < F)
    (hX : x + 1 = 2 * 11 ^ a * A * s) (hQ : q + 1 = 2 * 11 ^ b * B)
    (hS : s + 1 = 2 ^ v * 11 ^ d * F) (hv : v ≤ (u - 1) / 2 + 5)
    (hLow : a ≤ 3 ∨ b ≤ 3) :
    (2 : ℕ) ^ 172 < A * B * F := by
  rcases hu with rfl | rfl | rfl <;> cases sign
  · exact occupied_sophie_pair_cost_of_margins false margins2657Minus hSeed hA hB hF hX hQ hS hv hLow
  · exact occupied_sophie_pair_cost_of_margins true margins2657Plus hSeed hA hB hF hX hQ hS hv hLow
  · exact occupied_sophie_pair_cost_of_margins false margins2659Minus hSeed hA hB hF hX hQ hS hv hLow
  · exact occupied_sophie_pair_cost_of_margins true margins2659Plus hSeed hA hB hF hX hQ hS hv hLow
  · exact occupied_sophie_pair_cost_of_margins false margins2699Minus hSeed hA hB hF hX hQ hS hv hLow
  · exact occupied_sophie_pair_cost_of_margins true margins2699Plus hSeed hA hB hF hX hQ hS hv hLow

#print axioms occupied_sophie_pair_cost_of_margins
#print axioms occupied_sophie_pair_cost

end OMA.Erdos1052Z11NineTwoElevenOccupiedPairCost
