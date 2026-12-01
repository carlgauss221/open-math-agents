import Erdos1052Z11FarLightSmallSupplierAt2446Check
import Erdos1052Z11FarSmallBinaryCoreMultipliers
import Erdos1052Z11FarSmallBinaryOneExteriorSupport
import Mathlib.Data.ZMod.Basic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLightSmallSupplierAt2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryCoreMultipliers (far_small_binary_core_multiplier_mem)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open private free freeList free_lower from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

/-- Check that the existing core multiplier list is covered in the required range. -/
def lightPureMultiplierCheck (b : ℕ) : Bool :=
  (farSmallBinaryCoreMultiplierList b).all fun M =>
    if M ≤ lightPMultiplierCap then lightMultiplierTree.contains M else true

/-- Check that the required products of one exterior and at most one free factor are covered. -/
def lightMixedMultiplierCheck (b : ℕ) (ds : List ℕ) : Bool :=
  ds.all fun d => (1 :: freeList b).all fun f =>
    if d * f ≤ lightPMultiplierCap then lightMultiplierTree.contains (d * f) else true

theorem light_mixed_check_append {b : ℕ} {xs ys : List ℕ}
    (hx : lightMixedMultiplierCheck b xs = true) (hy : lightMixedMultiplierCheck b ys = true) :
    lightMixedMultiplierCheck b (xs ++ ys) = true := by
  unfold lightMixedMultiplierCheck at *
  rw [List.all_append, hx, hy]
  rfl

private def lightCoefficientCap : ℕ := (lightLimit + 1) / (2 * lightFloor)

private def coefficientInRange (C : ℕ) : Prop := C ≤ lightCoefficientCap ∧ C % 3 = 1

private instance (C : ℕ) : Decidable (coefficientInRange C) := by
  unfold coefficientInRange
  infer_instance

private def inverseCoefficient (t C : ℕ) : ℕ := ((C : ZMod t)⁻¹).val

private def supplierMaskCoverage (t i C : ℕ) : Bool :=
  (List.range 5).all fun band =>
    if C < lightSupplierBandLimit band then (lightSupplierMask t band).testBit i else true

private def supplierCoefficientCheck (t C : ℕ) : Bool :=
  if coefficientInRange C then
    let i := inverseCoefficient t C
    decide (i < t ∧ Nat.ModEq t (C * i) 1) &&
      ((lightSupplierTree t).contains (i * lightKeyRadix + C) && supplierMaskCoverage t i C)
  else true

/-- Check both supplier shapes in the inverse-residue tree for the seed index. -/
def lightCoefficientCatalogueCheck (t : ℕ) : Bool :=
  ((List.range 24).all fun j =>
    farTwoFreeMultiplierList.all fun M => supplierCoefficientCheck t (11 ^ j * M)) &&
  ((List.range 5).all fun j =>
    farNinePrimeList.all fun d => supplierCoefficientCheck t (11 ^ j * d))

private theorem product_mem_free_one {b : ℕ} {F : Finset ℕ}
    (hF : F ⊆ free b) (hCard : F.card ≤ 1) : (∏ f ∈ F, f) ∈ 1 :: freeList b := by
  by_cases hEmpty : F.card = 0
  · rw [Finset.card_eq_zero.mp hEmpty, Finset.prod_empty]
    exact List.mem_cons_self
  · have hOne : F.card = 1 := by omega
    obtain ⟨f, hSingle⟩ := Finset.card_eq_one.mp hOne
    have hf : f ∈ free b := hF (hSingle.symm ▸ Finset.mem_singleton_self f)
    rw [hSingle, Finset.prod_singleton]
    exact List.mem_cons_of_mem _ (List.mem_toFinset.mp hf)

private theorem pure_multiplier_contains {b : ℕ} {F : Finset ℕ}
    (hCheck : lightPureMultiplierCheck b = true)
    (hb : b ∈ partners) (hF : F ⊆ free b) (hCard : F.card ≤ 3)
    (hBound : (∏ f ∈ F, f) ≤ lightPMultiplierCap) :
    lightMultiplierTree.contains (∏ f ∈ F, f) = true := by
  have hScale : 2 * (∏ f ∈ F, f) ≤ 10 ^ 45 :=
    (Nat.mul_le_mul_left 2 hBound).trans (by decide +kernel)
  have hMem := far_small_binary_core_multiplier_mem hb hF
    (hCard.trans (by decide : 3 ≤ 4)) hScale
  have h := List.all_eq_true.mp hCheck _ hMem
  rwa [if_pos hBound] at h

private theorem mixed_multiplier_contains {b d : ℕ} {F : Finset ℕ}
    (hCheck : lightMixedMultiplierCheck b farNinePrimeList = true)
    (hd : d ∈ farNinePrimeList) (hF : F ⊆ free b) (hCard : F.card ≤ 1)
    (hBound : d * (∏ f ∈ F, f) ≤ lightPMultiplierCap) :
    lightMultiplierTree.contains (d * ∏ f ∈ F, f) = true := by
  have hRow := List.all_eq_true.mp hCheck d hd
  have h := List.all_eq_true.mp hRow _ (product_mem_free_one hF hCard)
  rwa [if_pos hBound] at h

private theorem coefficient_in_range_of_shape {p x C : ℕ}
    (hpLo : lightFloor ≤ p) (hxHi : x ≤ lightLimit)
    (hpMod : p % 3 = 1) (hxMod : x % 3 = 1)
    (hShape : x + 1 = 2 * p * C) : coefficientInRange C := by
  have hCut : C ≤ lightCoefficientCap := (Nat.le_div_iff_mul_le (by decide)).mpr (by
    rw [Nat.mul_comm C]
    exact (Nat.mul_le_mul_right C (Nat.mul_le_mul_left 2 hpLo)).trans
      (hShape ▸ Nat.succ_le_succ hxHi))
  have hpClass : Nat.ModEq 3 p 1 := hpMod
  have hxClass : Nat.ModEq 3 x 1 := hxMod
  have hP : Nat.ModEq 3 (x + 1) (2 * C) := by
    rw [hShape, Nat.mul_assoc]
    simpa only [Nat.one_mul] using (hpClass.mul_right C).mul_left 2
  have hTwo : Nat.ModEq 3 (2 * C) (2 * 1) := hP.symm.trans (hxClass.add_right 1)
  exact ⟨hCut, Nat.ModEq.cancel_left_of_coprime (by decide) hTwo⟩

private theorem supplier_product_mod_of_order {p x C t : ℕ}
    (hxLo : 1 ≤ x) (hOrder : 4 * t ∣ x - 1)
    (hShape : x + 1 = 2 * p * C) : Nat.ModEq t (p * C) 1 := by
  obtain ⟨k, hk⟩ := hOrder
  rw [show 4 * t * k = 4 * (t * k) by ac_rfl] at hk
  rw [Nat.mul_assoc] at hShape
  have hEq : p * C = 2 * (t * k) + 1 := by omega
  have hDvd : t ∣ 2 * (t * k) := ⟨2 * k, by ac_rfl⟩
  exact hEq.symm ▸ ((Nat.modEq_zero_iff_dvd.mpr hDvd).add_right 1)

private theorem supplier_data_of_coefficient_check {t p C : ℕ}
    (hCheck : supplierCoefficientCheck t C = true)
    (hRange : coefficientInRange C) (hProduct : Nat.ModEq t (p * C) 1)
    (hCoeffCap : C ≤ lightSupplierBound p) (hPCap : lightSupplierBound p < lightKeyRadix) :
    (lightSupplierTree t).contains ((p % t) * lightKeyRadix + C) = true ∧
      (lightSupplierMask t (lightSupplierBand (lightSupplierBound p))).testBit (p % t) = true := by
  let i := inverseCoefficient t C
  unfold supplierCoefficientCheck at hCheck
  rw [if_pos hRange] at hCheck
  obtain ⟨hI, hRest⟩ := Bool.and_eq_true_iff.mp hCheck
  obtain ⟨hContains, hMask⟩ := Bool.and_eq_true_iff.mp hRest
  obtain ⟨hi, hInv⟩ : i < t ∧ Nat.ModEq t (C * i) 1 := of_decide_eq_true hI
  have hPInv : Nat.ModEq t p i := by
    calc
      p ≡ p * 1 [MOD t] := by rw [Nat.mul_one]
      _ ≡ p * (C * i) [MOD t] := hInv.symm.mul_left p
      _ ≡ (p * C) * i [MOD t] := by rw [Nat.mul_assoc]
      _ ≡ 1 * i [MOD t] := hProduct.mul_right i
      _ ≡ i [MOD t] := by rw [Nat.one_mul]
  have hMod : p % t = i % t := hPInv
  have hEq : p % t = i := hMod.trans (Nat.mod_eq_of_lt hi)
  rw [hEq]
  refine ⟨hContains, ?_⟩
  obtain ⟨hBand, hBandCap⟩ := light_supplier_band_covers hPCap
  have hBit := List.all_eq_true.mp hMask _ (List.mem_range.mpr hBand)
  rwa [if_pos (hCoeffCap.trans_lt hBandCap)] at hBit

private theorem supplier_coefficient_cover_core {t j M : ℕ}
    (hCheck : lightCoefficientCatalogueCheck t = true)
    (hj : j ≤ 23) (hM : M ∈ farTwoFreeMultiplierList) :
    supplierCoefficientCheck t (11 ^ j * M) = true := by
  have h := (Bool.and_eq_true_iff.mp hCheck).1
  exact List.all_eq_true.mp (List.all_eq_true.mp h j (List.mem_range.mpr (by omega))) M hM

private theorem supplier_coefficient_cover_exterior {t j d : ℕ}
    (hCheck : lightCoefficientCatalogueCheck t = true)
    (hj : j ≤ 4) (hd : d ∈ farNinePrimeList) :
    supplierCoefficientCheck t (11 ^ j * d) = true := by
  have h := (Bool.and_eq_true_iff.mp hCheck).2
  exact List.all_eq_true.mp (List.all_eq_true.mp h j (List.mem_range.mpr (by omega))) d hd

private theorem odd_part_bounds_for_p {p a j M : ℕ}
    (hp : p + 1 ≤ lightPSuccessorCap) (ha : 26 ≤ a)
    (hM : 0 < M) (hShape : p + 1 = 2 ^ a * 11 ^ j * M) :
    j ≤ 35 ∧ M ≤ lightPMultiplierCap := by
  have hTwo := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hLower := Nat.mul_le_mul_right (11 ^ j * M) hTwo
  have hUpper : 2 ^ 26 * (11 ^ j * M) ≤ lightPSuccessorCap := hLower.trans (by
    rw [← Nat.mul_assoc, ← hShape]
    exact hp)
  have hOddCap : 11 ^ j * M ≤ lightPMultiplierCap :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm (11 ^ j * M)] using hUpper)
  have hMCap := (Nat.le_mul_of_pos_left M (Nat.pow_pos (by decide : 0 < (11 : ℕ)))).trans hOddCap
  have hj : j ≤ 35 := by
    by_contra! hHigh
    have hLo : (11 : ℕ) ^ 36 ≤ 11 ^ j * M :=
      (Nat.pow_le_pow_right (by decide) hHigh).trans (Nat.le_mul_of_pos_right _ hM)
    exact (by decide +kernel : lightPMultiplierCap < (11 : ℕ) ^ 36).not_ge (hLo.trans hOddCap)
  exact ⟨hj, hMCap⟩

/-- The verified finite checks rule out a small seed prime supported by the lighter nonseed. -/
theorem far_light_small_supplier_not_dvd_at_2446_of_checks {b base t a p x : ℕ}
    (hArithmetic : lightArithmeticRangeCheck 0 2088 = true)
    (hPure : lightPureMultiplierCheck b = true)
    (hMixed : lightMixedMultiplierCheck b farNinePrimeList = true)
    (hCoefficients : lightCoefficientCatalogueCheck t = true)
    (hb : b ∈ partners) (hIdx : (base,t) ∈ lightSeedIndices)
    (haLo : 26 ≤ a) (haHi : a ≤ 83)
    (hpLo : 58922351164924629223 ≤ p) (hpHi : 2 * p ≤ 10 ^ 45 + 1) (hxHi : x ≤ 10 ^ 45)
    (hpMod : p % 3 = 1) (hxMod : x % 3 = 1)
    (hpShape :
      (∃ (j : ℕ) (F : Finset ℕ), F ⊆ free b ∧ F.card ≤ 3 ∧
        p + 1 = 2 ^ a * 11 ^ j * ∏ f ∈ F, f) ∨
      (∃ d ∈ farNinePrimeList, ∃ (j : ℕ) (F : Finset ℕ), F ⊆ free b ∧ F.card ≤ 1 ∧
        p + 1 = 2 ^ a * 11 ^ j * d * ∏ f ∈ F, f))
    (hxShape :
      (∃ (j : ℕ) (F : Finset ℕ), F ⊆ free b ∧ F.card ≤ 2 ∧
        x + 1 = 2 * 11 ^ j * p * ∏ f ∈ F, f) ∨
      (∃ d ∈ farNinePrimeList, ∃ j : ℕ, x + 1 = 2 * 11 ^ j * p * d))
    (hxOrder : 4 * t ∣ x - 1) :
    ¬ x ∣ base ^ (2 * t) + 1 := by
  have hpPos : 0 < p := (by decide : 0 < lightFloor).trans_le hpLo
  have hpSucc : p + 1 ≤ lightPSuccessorCap := Nat.succ_le_succ
    ((Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_comm 2 p ▸ hpHi))
  have hFreeProd {F : Finset ℕ} (hF : F ⊆ free b) : 0 < ∏ f ∈ F, f :=
    Finset.prod_pos fun f hf => (by decide : 0 < 907039141).trans_le (free_lower b hb f (hF hf))
  have hFloorD {d : ℕ} (hd : d ∈ farNinePrimeList) : lightFloor ≤ d :=
    (OMA.Erdos1052Z11NearExactTenSeedCore.CoreTree.valid_spec
      OMA.Erdos1052Z11FarNineCatalogData.far_nine_prime_tree_valid).2.2 d hd |>.1
  have hpCheck : lightGatedSupplierCheck p base t = true := by
    rcases hpShape with ⟨j, F, hF, hCard, hShape⟩ | ⟨d, hd, j, F, hF, hCard, hShape⟩
    · obtain ⟨hj, hBound⟩ := odd_part_bounds_for_p hpSucc haLo (hFreeProd hF) hShape
      exact light_supplier_check_of_arithmetic_row (light_arithmetic_row_of_range_check hArithmetic haLo haHi hj)
        hIdx (pure_multiplier_contains hPure hb hF hCard hBound) hpLo hpSucc hpMod hShape
    · have hShape' : p + 1 = 2 ^ a * 11 ^ j * (d * ∏ f ∈ F, f) := by
        simpa only [← Nat.mul_assoc] using hShape
      have hMPos := Nat.mul_pos ((by decide : 0 < lightFloor).trans_le (hFloorD hd)) (hFreeProd hF)
      obtain ⟨hj, hBound⟩ := odd_part_bounds_for_p hpSucc haLo hMPos hShape'
      exact light_supplier_check_of_arithmetic_row (light_arithmetic_row_of_range_check hArithmetic haLo haHi hj)
        hIdx (mixed_multiplier_contains hMixed hd hF hCard hBound) hpLo hpSucc hpMod hShape'
  have hxPos : 1 ≤ x := by omega
  have finish {C : ℕ} (hShape : x + 1 = 2 * p * C)
      (hCheck : coefficientInRange C → supplierCoefficientCheck t C = true) :
      ¬ x ∣ base ^ (2 * t) + 1 := by
    have hRange := coefficient_in_range_of_shape hpLo hxHi hpMod hxMod hShape
    have hCoeffCap : C ≤ lightSupplierBound p := (Nat.le_div_iff_mul_le
      (Nat.mul_pos (by decide) hpPos)).mpr (by
        rw [Nat.mul_comm C, ← hShape]
        exact Nat.succ_le_succ hxHi)
    have hRadixCap : lightCoefficientCap < lightKeyRadix := by decide +kernel
    have hPCap : lightSupplierBound p < lightKeyRadix :=
      (Nat.div_le_div_left (Nat.mul_le_mul_left 2 hpLo) (by decide)).trans_lt hRadixCap
    obtain ⟨hKey, hGate⟩ := supplier_data_of_coefficient_check (hCheck hRange) hRange
      (supplier_product_mod_of_order hxPos hxOrder hShape) hCoeffCap hPCap
    have hSupplier : lightSupplierCheck p base t = true := by
      unfold lightGatedSupplierCheck at hpCheck
      rwa [if_pos hGate] at hpCheck
    exact not_dvd_of_light_supplier_check hSupplier hKey rfl (hRange.1.trans_lt hRadixCap)
      hxHi hpPos hShape
  rcases hxShape with ⟨j, F, hF, hCard, hShape⟩ | ⟨d, hd, j, hShape⟩
  · let M := ∏ f ∈ F, f
    have hShape' : x + 1 = 2 * p * (11 ^ j * M) := hShape.trans (by dsimp only [M]; ac_rfl)
    apply finish hShape'
    intro hRange
    have hj : j ≤ 23 := by
      by_contra! hHigh
      have hLo : (11 : ℕ) ^ 24 ≤ 11 ^ j * M :=
        (Nat.pow_le_pow_right (by decide) hHigh).trans (Nat.le_mul_of_pos_right _ (hFreeProd hF))
      exact (by decide +kernel : lightCoefficientCap < (11 : ℕ) ^ 24).not_ge (hLo.trans hRange.1)
    exact supplier_coefficient_cover_core hCoefficients hj (far_two_free_multiplier_mem hb hF hCard)
  · have hShape' : x + 1 = 2 * p * (11 ^ j * d) := hShape.trans (by ac_rfl)
    apply finish hShape'
    intro hRange
    have hj : j ≤ 4 := by
      by_contra! hHigh
      have hLo : (11 : ℕ) ^ 5 * lightFloor ≤ 11 ^ j * d :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hHigh) (hFloorD hd)
      exact (by decide +kernel : lightCoefficientCap < (11 : ℕ) ^ 5 * lightFloor).not_ge
        (hLo.trans hRange.1)
    exact supplier_coefficient_cover_exterior hCoefficients hj hd

end OMA.Erdos1052Z11FarLightSmallSupplierAt2446
