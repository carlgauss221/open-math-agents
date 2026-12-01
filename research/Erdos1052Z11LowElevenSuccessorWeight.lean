import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11LowElevenSuccessorWeight

set_option exponentiation.threshold 3000
set_option maxRecDepth 10000

private theorem exists_successor_correction {A y r a : ℕ}
    (hy : 1 ≤ y) (hSeed : a * y = A) (hDiv : r ∣ y + 1) :
    ∃ D, a ∣ D ∧ D * r ≤ 4 * A ∧ r + 1 ∣ A + D := by
  obtain ⟨c, hY⟩ := hDiv
  let D := a + a * c
  have hc : 1 ≤ c := by
    by_cases hcZero : c = 0
    · rw [hcZero, Nat.mul_zero] at hY
      omega
    · omega
  have ha : a ≤ A := by
    rw [← hSeed]
    exact Nat.le_mul_of_pos_right a hy
  have hProduct : (a * c) * r = A + a := calc
    _ = a * (r * c) := by ac_rfl
    _ = a * (y + 1) := congrArg (a * ·) hY.symm
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, hSeed]
  have hAR : a * r ≤ A + a := calc
    _ ≤ (a * c) * r := Nat.mul_le_mul_right r (Nat.le_mul_of_pos_right a hc)
    _ = _ := hProduct
  have hDR : D * r ≤ 4 * A := calc
    _ = a * r + (a * c) * r := Nat.add_mul _ _ _
    _ ≤ (A + a) + (A + a) := Nat.add_le_add hAR (by rw [hProduct])
    _ ≤ 4 * A := by omega
  have hID : A + D = (a * c) * (r + 1) := by
    rw [Nat.mul_add, Nat.mul_one, hProduct]
    dsimp only [D]
    omega
  have hDvd : a ∣ D := ⟨1 + c, by rw [Nat.mul_add, Nat.mul_one]⟩
  exact ⟨D, hDvd, hDR, by rw [hID]; exact Nat.dvd_mul_left _ _⟩

/-- A residue gap and a bound on the seed size exclude a supplier to a
nonseed with binary successor valuation at least `t + 1`. -/
theorem eleven_successor_weight_impossible_of_gap {e y r a t k : ℕ}
    (hScale : 4 * (1 + (11 : ℕ) ^ e) ≤ 2 ^ k * 2 ^ t)
    (hRemPos : 0 < (1 + (11 : ℕ) ^ e) % 2 ^ (t + 1))
    (hGap : (1 + (11 : ℕ) ^ e) % 2 ^ (t + 1) + 2 ^ k < 2 ^ (t + 1))
    (hy : 1 ≤ y) (hSeed : a * y = 1 + 11 ^ e)
    (hDiv : r ∣ y + 1) (hPow : (2 : ℕ) ^ (t + 1) ∣ r + 1) : False := by
  let A : ℕ := 1 + 11 ^ e
  change a * y = A at hSeed
  obtain ⟨D, _, hDR, hDvd⟩ := exists_successor_correction hy hSeed hDiv
  have hr : (2 : ℕ) ^ t ≤ r := by
    have hSize := Nat.le_of_dvd (Nat.succ_pos r) hPow
    rw [Nat.pow_succ] at hSize
    have hPos : (0 : ℕ) < 2 ^ t := Nat.pow_pos (by decide)
    omega
  have hD : D ≤ (2 : ℕ) ^ k :=
    Nat.le_of_mul_le_mul_right
      (Nat.le_trans (Nat.mul_le_mul_left D hr) (Nat.le_trans hDR hScale))
      (Nat.pow_pos (by decide))
  have hDVD : (2 : ℕ) ^ (t + 1) ∣ A + D := Nat.dvd_trans hPow hDvd
  have hLt : A % 2 ^ (t + 1) + D < 2 ^ (t + 1) :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hD _) hGap
  have hDLt : D < (2 : ℕ) ^ (t + 1) := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hLt
  have hRem : (A + D) % 2 ^ (t + 1) = A % 2 ^ (t + 1) + D := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hDLt, Nat.mod_eq_of_lt hLt]
  have hZero := hRem.symm.trans (Nat.mod_eq_zero_of_dvd hDVD)
  exact (Nat.ne_of_gt (Nat.lt_of_lt_of_le hRemPos (Nat.le_add_right _ _))) hZero

private def successorGapCheck (e t k : ℕ) : Bool :=
  let A : ℕ := 1 + 11 ^ e
  decide (4 * A ≤ 2 ^ k * 2 ^ t ∧
    0 < A % 2 ^ (t + 1) ∧ A % 2 ^ (t + 1) + 2 ^ k < 2 ^ (t + 1))

private theorem impossible_of_gap_check {e y r a t k : ℕ}
    (hCheck : successorGapCheck e t k = true)
    (hy : 1 ≤ y) (hSeed : a * y = 1 + 11 ^ e)
    (hDiv : r ∣ y + 1) (hPow : (2 : ℕ) ^ (t + 1) ∣ r + 1) : False := by
  have hAll : 4 * (1 + (11 : ℕ) ^ e) ≤ 2 ^ k * 2 ^ t ∧
      0 < (1 + (11 : ℕ) ^ e) % 2 ^ (t + 1) ∧
      (1 + (11 : ℕ) ^ e) % 2 ^ (t + 1) + 2 ^ k < 2 ^ (t + 1) :=
    of_decide_eq_true hCheck
  exact eleven_successor_weight_impossible_of_gap hAll.1 hAll.2.1 hAll.2.2 hy hSeed hDiv hPow

/-- A factor of the low eleven seed cannot supply a divisor whose successor
has binary valuation at least 737. -/
theorem low_eleven_successor_weight_impossible {e y r a : ℕ}
    (he : e = 382 ∨ e = 386) (hy : 1 ≤ y) (hSeed : a * y = 1 + 11 ^ e)
    (hDiv : r ∣ y + 1) (hPow : (2 : ℕ) ^ 737 ∣ r + 1) : False := by
  have hCheck : successorGapCheck e 736 604 = true := by
    rcases he with rfl | rfl <;> decide +kernel
  exact impossible_of_gap_check hCheck hy hSeed hDiv hPow

private theorem below_1138_gap_checks :
    (List.range 75).all (fun i => successorGapCheck (838 + 4 * i) 2068 1860) = true := by
  decide +kernel

/-- The 75 exponents in this window exclude binary successor valuation
at least 2069 for a divisor supplied by an eleven-seed factor. -/
theorem eleven_successor_weight_impossible_below_1138 {e y r a : ℕ}
    (hLo : 838 ≤ e) (hHi : e < 1138) (he : e % 4 = 2)
    (hy : 1 ≤ y) (hSeed : a * y = 1 + 11 ^ e)
    (hDiv : r ∣ y + 1) (hPow : (2 : ℕ) ^ 2069 ∣ r + 1) : False := by
  let i := (e - 838) / 4
  have hi : i < 75 := by dsimp only [i]; omega
  have heEq : e = 838 + 4 * i := by dsimp only [i]; omega
  have hCheck : successorGapCheck (838 + 4 * i) 2068 1860 = true :=
    List.all_eq_true.mp below_1138_gap_checks i (List.mem_range.mpr hi)
  rw [← heEq] at hCheck
  exact impossible_of_gap_check hCheck hy hSeed hDiv hPow

private def upperWindowCorrectionExponent (e : ℕ) : ℕ :=
  346 * e / 100 + 3 - 2068

private theorem through_1194_gap_checks :
    (List.range 15).all (fun i =>
      let e := 1138 + 4 * i
      successorGapCheck e 2068 (upperWindowCorrectionExponent e)) = true := by
  decide +kernel

/-- Each exponent in the extended window retains enough room for the
correction at binary successor valuation 2069. -/
theorem eleven_successor_weight_impossible_below_1198 {e y r a : ℕ}
    (hLo : 838 ≤ e) (hHi : e < 1198) (he : e % 4 = 2)
    (hy : 1 ≤ y) (hSeed : a * y = 1 + 11 ^ e)
    (hDiv : r ∣ y + 1) (hPow : (2 : ℕ) ^ 2069 ∣ r + 1) : False := by
  by_cases hBefore : e < 1138
  · exact eleven_successor_weight_impossible_below_1138 hLo hBefore he hy hSeed hDiv hPow
  let i := (e - 1138) / 4
  have hi : i < 15 := by dsimp only [i]; omega
  have heEq : e = 1138 + 4 * i := by dsimp only [i]; omega
  have hCheck : successorGapCheck (1138 + 4 * i) 2068
      (upperWindowCorrectionExponent (1138 + 4 * i)) = true :=
    List.all_eq_true.mp through_1194_gap_checks i (List.mem_range.mpr hi)
  rw [← heEq] at hCheck
  exact impossible_of_gap_check hCheck hy hSeed hDiv hPow

/-- Binary successor weight cutoffs for the four remaining short eleven exponents. -/
def shortElevenSuccessorWeightCutoff (e : ℕ) : ℕ :=
  if e = 838 then 1453 else if e = 842 then 1461 else if e = 898 then 1557 else 1584

/-- An eleven-seed factor cannot supply a divisor at the cutoff for its exponent. -/
theorem short_eleven_successor_weight_impossible {e y r a : ℕ}
    (he : e = 838 ∨ e = 842 ∨ e = 898 ∨ e = 914)
    (hy : 1 ≤ y) (hSeed : a * y = 1 + 11 ^ e)
    (hDiv : r ∣ y + 1) (hPow : (2 : ℕ) ^ shortElevenSuccessorWeightCutoff e ∣ r + 1) :
    False := by
  rcases he with rfl | rfl | rfl | rfl
  · exact impossible_of_gap_check (t := 1452) (k := 1450) (by decide +kernel) hy hSeed hDiv hPow
  · exact impossible_of_gap_check (t := 1460) (k := 1455) (by decide +kernel) hy hSeed hDiv hPow
  · exact impossible_of_gap_check (t := 1556) (k := 1553) (by decide +kernel) hy hSeed hDiv hPow
  · exact impossible_of_gap_check (t := 1583) (k := 1581) (by decide +kernel) hy hSeed hDiv hPow

private def correctionResidue (Y M : ℕ) : ℕ := M - Y % M

private def correctionCap (Y M : ℕ) : ℕ := (4 * Y) / (M - 1)

private def correctionCount (Y M : ℕ) : ℕ :=
  if correctionResidue Y M ≤ correctionCap Y M then
    (correctionCap Y M - correctionResidue Y M) / M + 1
  else 0

private def correctionCoprimeCheck (Y M : ℕ) : Bool :=
  decide (0 < Y % M) &&
    (List.range (correctionCount Y M)).all (fun i =>
      decide (Nat.gcd (M * i + correctionResidue Y M) Y = 1))

private theorem correction_mod_eq {Y D M : ℕ} (hM : 0 < M) (hYRem : 0 < Y % M)
    (hDvd : M ∣ Y + D) : D % M = correctionResidue Y M := by
  have hYlt : Y % M < M := Nat.mod_lt _ hM
  have hResidueLt : correctionResidue Y M < M := by unfold correctionResidue; omega
  have hSum : Y % M + correctionResidue Y M = M := by unfold correctionResidue; omega
  have hResidue : Y + correctionResidue Y M ≡ 0 [MOD M] := calc
    _ ≡ Y % M + correctionResidue Y M [MOD M] :=
      (Nat.mod_modEq Y M).symm.add_right _
    _ ≡ 0 [MOD M] := by rw [hSum]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl M)
  have hZero : Y + D ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr hDvd
  have hMod := Nat.ModEq.add_left_cancel' Y (hZero.trans hResidue.symm)
  change D % M = correctionResidue Y M % M at hMod
  rw [Nat.mod_eq_of_lt hResidueLt] at hMod
  exact hMod

private theorem impossible_of_correction_coprime_check {Y y r d M : ℕ}
    (hM : 1 < M) (hCheck : correctionCoprimeCheck Y M = true)
    (hd : 1 < d) (hy : 1 ≤ y) (hSeed : d * y = Y)
    (hDiv : r ∣ y + 1) (hPow : M ∣ r + 1) : False := by
  obtain ⟨hRemChecked, hRows⟩ := Bool.and_eq_true_iff.mp hCheck
  have hRem : 0 < Y % M := of_decide_eq_true hRemChecked
  obtain ⟨D, hDDvd, hDR, hDvd⟩ := exists_successor_correction hy hSeed hDiv
  have hr : M - 1 ≤ r := by
    have hSize := Nat.le_of_dvd (Nat.succ_pos r) hPow
    omega
  have hCap : D ≤ correctionCap Y M :=
    (Nat.le_div_iff_mul_le (by omega : 0 < M - 1)).mpr
      ((Nat.mul_le_mul_left D hr).trans hDR)
  have hResidue := correction_mod_eq (show 0 < M by omega) hRem (hPow.trans hDvd)
  have hRLe : correctionResidue Y M ≤ correctionCap Y M := by
    rw [← hResidue]
    exact (Nat.mod_le D M).trans hCap
  let i := D / M
  have hRecover : M * i + correctionResidue Y M = D := by
    rw [← hResidue]
    exact Nat.div_add_mod D M
  have hi : i < correctionCount Y M := by
    rw [correctionCount, if_pos hRLe]
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr
    rw [Nat.mul_comm i]
    omega
  have hRow := List.all_eq_true.mp hRows i (List.mem_range.mpr hi)
  have hGcd : Nat.gcd (M * i + correctionResidue Y M) Y = 1 := of_decide_eq_true hRow
  rw [hRecover] at hGcd
  have hdCommon : d ∣ Nat.gcd D Y := Nat.dvd_gcd hDDvd ⟨y, hSeed.symm⟩
  rw [hGcd] at hdCommon
  exact hd.not_ge (Nat.le_of_dvd (by decide) hdCommon)

/-- Cutoffs for the four short eleven exponents when the normalized seed
has a nontrivial cofactor apart from the supplier. -/
def shortElevenSmallFactorSuccessorWeightCutoff (e : ℕ) : ℕ :=
  if e = 838 then 1445 else if e = 842 then 1451 else if e = 898 then 1548 else 1576

/-- Every bounded correction for these cutoffs is coprime to the normalized
eleven seed. The supplier's other seed factors would divide the correction. -/
theorem short_eleven_successor_weight_impossible_of_small_factor {e y r d : ℕ}
    (he : e = 838 ∨ e = 842 ∨ e = 898 ∨ e = 914) (hd : (2 : ℕ) ^ 64 ≤ d)
    (hy : 1 ≤ y) (hSeed : d * y = (1 + 11 ^ e) / 122) (hDiv : r ∣ y + 1)
    (hPow : (2 : ℕ) ^ shortElevenSmallFactorSuccessorWeightCutoff e ∣ r + 1) :
    False := by
  have hd' : 1 < d := (by decide : (1 : ℕ) < 2 ^ 64).trans_le hd
  rcases he with rfl | rfl | rfl | rfl <;>
    exact impossible_of_correction_coprime_check (by decide +kernel) (by decide +kernel)
      hd' hy hSeed hDiv hPow

#print axioms eleven_successor_weight_impossible_of_gap
#print axioms low_eleven_successor_weight_impossible
#print axioms eleven_successor_weight_impossible_below_1138
#print axioms eleven_successor_weight_impossible_below_1198
#print axioms short_eleven_successor_weight_impossible
#print axioms short_eleven_successor_weight_impossible_of_small_factor

end OMA.Erdos1052Z11LowElevenSuccessorWeight
