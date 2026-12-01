import Erdos1052Z11FarLightSmallSupplierAt2446Data
import Erdos1052Z11NearNineResidueBucketData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLightSmallSupplierAt2446

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open private between mem_between_of_contains from Erdos1052Z11NearNineResidueBucketData

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 6000

def lightFloor : ℕ := 58922351164924629223
def lightLimit : ℕ := 10 ^ 45
def lightPSuccessorCap : ℕ := (lightLimit + 1) / 2 + 1
def lightPMultiplierCap : ℕ := lightPSuccessorCap / 2 ^ 26
def lightKeyRadix : ℕ := 10 ^ 25

def lightSeedIndices : List (ℕ × ℕ) := [(2, 2657), (2, 2659), (11, 1223)]

def lightSupplierBound (p : ℕ) : ℕ := (lightLimit + 1) / (2 * p)

/-- For one seed, inspect only the coefficient interval allowed by the order and the size. -/
def lightSupplierCheck (p base t : ℕ) : Bool :=
  let lo := (p % t) * lightKeyRadix
  (between lo (lo + min (lightSupplierBound p + 1) lightKeyRadix) (lightSupplierTree t)).all fun key =>
    decide ((base ^ (2 * t) + 1) % (2 * p * (key % lightKeyRadix) - 1) ≠ 0)

def lightSupplierBandLimit : ℕ → ℕ
  | 0 => 2 ^ 8
  | 1 => 2 ^ 16
  | 2 => 2 ^ 32
  | 3 => 2 ^ 56
  | _ => lightKeyRadix

def lightSupplierBand (cap : ℕ) : ℕ :=
  if cap < 2 ^ 8 then 0 else if cap < 2 ^ 16 then 1 else if cap < 2 ^ 32 then 2
  else if cap < 2 ^ 56 then 3 else 4

theorem light_supplier_band_covers {cap : ℕ} (hCap : cap < lightKeyRadix) :
    lightSupplierBand cap < 5 ∧ cap < lightSupplierBandLimit (lightSupplierBand cap) := by
  unfold lightSupplierBand
  split
  · exact ⟨by decide, by assumption⟩
  split
  · exact ⟨by decide, by assumption⟩
  split
  · exact ⟨by decide, by assumption⟩
  split
  · exact ⟨by decide, by assumption⟩
  · exact ⟨by decide, hCap⟩

/-- Skip the tree lookup if the residue has no coefficient below the band's upper bound. -/
def lightGatedSupplierCheck (p base t : ℕ) : Bool :=
  let band := lightSupplierBand (lightSupplierBound p)
  if (lightSupplierMask t band).testBit (p % t) then lightSupplierCheck p base t else true

private def minMultiplier (scale : ℕ) : ℕ := (lightFloor + scale) / scale
private def maxMultiplier (scale : ℕ) : ℕ := lightPSuccessorCap / scale

/-- Check all feasible multipliers for a fixed pair of powers in the smaller successor. -/
def lightArithmeticRowCheck (a j : ℕ) : Bool :=
  let scale := 2 ^ a * 11 ^ j
  (between (minMultiplier scale) (maxMultiplier scale + 1) lightMultiplierTree).all fun M =>
    let p := scale * M - 1
    if p % 3 = 1 then
      lightSeedIndices.all fun index => lightGatedSupplierCheck p index.1 index.2
    else true

def lightArithmeticRangeCheck (start count : ℕ) : Bool :=
  (List.range' start count).all fun k => lightArithmeticRowCheck (26 + k / 36) (k % 36)

theorem light_arithmetic_range_append {start n m : ℕ}
    (hFirst : lightArithmeticRangeCheck start n = true)
    (hSecond : lightArithmeticRangeCheck (start + n) m = true) :
    lightArithmeticRangeCheck start (n + m) = true := by
  unfold lightArithmeticRangeCheck at *
  rw [← List.range'_append_1, List.all_append, hFirst, hSecond]
  rfl

theorem light_arithmetic_row_of_range_check
    (hCheck : lightArithmeticRangeCheck 0 2088 = true)
    {a j : ℕ} (haLo : 26 ≤ a) (haHi : a ≤ 83) (hj : j ≤ 35) :
    lightArithmeticRowCheck a j = true := by
  let k := (a - 26) * 36 + j
  have hk : k ∈ List.range' 0 2088 := List.mem_range'_1.mpr ⟨Nat.zero_le _, by dsimp [k]; omega⟩
  have ha : 26 + k / 36 = a := by dsimp only [k]; omega
  have hj' : k % 36 = j := by dsimp only [k]; omega
  have h := List.all_eq_true.mp hCheck k hk
  rwa [ha, hj'] at h

/-- Lift a verified arithmetic row to the exact smaller successor used in the proof. -/
theorem light_supplier_check_of_arithmetic_row {a j M p base t : ℕ}
    (hCheck : lightArithmeticRowCheck a j = true)
    (hIndex : (base, t) ∈ lightSeedIndices)
    (hMult : lightMultiplierTree.contains M = true)
    (hpLo : lightFloor ≤ p) (hpHi : p + 1 ≤ lightPSuccessorCap)
    (hpMod : p % 3 = 1) (hShape : p + 1 = 2 ^ a * 11 ^ j * M) :
    lightGatedSupplierCheck p base t = true := by
  let scale := 2 ^ a * 11 ^ j
  have hEq : p + 1 = scale * M := hShape
  have hPos : 0 < scale := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hLo : minMultiplier scale ≤ M := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hPos).mpr
    change lightFloor + scale < (M + 1) * scale
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm M scale, ← hEq]
    omega
  have hHi : M < maxMultiplier scale + 1 := Nat.lt_succ_of_le
    ((Nat.le_div_iff_mul_le hPos).mpr (Nat.mul_comm scale M ▸ hEq ▸ hpHi))
  have hM := mem_between_of_contains hMult hLo hHi
  have h := List.all_eq_true.mp hCheck M hM
  have hpEq : scale * M - 1 = p := by rw [← hEq, Nat.add_sub_cancel]
  change (if (scale * M - 1) % 3 = 1 then
    lightSeedIndices.all fun index => lightGatedSupplierCheck (scale * M - 1) index.1 index.2 else true) = true at h
  rw [hpEq, if_pos hpMod] at h
  exact List.all_eq_true.mp h (base, t) hIndex

/-- A checked supplier interval rules out divisibility for each coefficient it contains. -/
theorem not_dvd_of_light_supplier_check {p x base t C i : ℕ}
    (hCheck : lightSupplierCheck p base t = true)
    (hKey : (lightSupplierTree t).contains (i * lightKeyRadix + C) = true)
    (hi : p % t = i) (hRadix : C < lightKeyRadix)
    (hxHi : x ≤ lightLimit) (hpPos : 0 < p) (hShape : x + 1 = 2 * p * C) :
    ¬ x ∣ base ^ (2 * t) + 1 := by
  let lo := i * lightKeyRadix
  have hC : C ≤ lightSupplierBound p :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hpPos)).mpr
      (by rw [Nat.mul_comm C, ← hShape]; exact Nat.succ_le_succ hxHi)
  have hRange : C < min (lightSupplierBound p + 1) lightKeyRadix :=
    Nat.lt_min.mpr ⟨Nat.lt_succ_of_le hC, hRadix⟩
  have hMem := mem_between_of_contains hKey (Nat.le_add_right lo C) (Nat.add_lt_add_left hRange lo)
  unfold lightSupplierCheck at hCheck
  simp only [hi] at hCheck
  have h := of_decide_eq_true (List.all_eq_true.mp hCheck (lo + C) hMem)
  have hMod : (lo + C) % lightKeyRadix = C := Nat.mul_add_mod_of_lt hRadix
  rw [hMod, ← hShape, Nat.add_sub_cancel] at h
  exact fun hDvd => h (Nat.mod_eq_zero_of_dvd hDvd)

end OMA.Erdos1052Z11FarLightSmallSupplierAt2446
