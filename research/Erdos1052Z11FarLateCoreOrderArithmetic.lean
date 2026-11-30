import Erdos1052Z11FarLateMultiplierData
import Erdos1052Z11FarFourBinaryIndexCatalogs

namespace OMA.Erdos1052Z11FarLateCoreOrderArithmetic

open OMA.Erdos1052Z11FarFourBinaryIndexCatalogs (farSingleSophieFourBinaryIndexList)

private def eighthFloor : ℕ := 58922351164924629223
private def eighthCutoff : ℕ := 11 * 10 ^ 27
private def ninthCutoff : ℕ := 18 * 10 ^ 28

private def coreCandidate (a j M : ℕ) : ℕ :=
  2 ^ a * (11 ^ j * M) - 1

private def ninthCandidate (k w : ℕ) : ℕ :=
  2 * 11 ^ k * w - 1

private def pureCoreCellCheck (M j : ℕ) : Bool :=
  let p := coreCandidate 1 j M
  if 5 < p ∧ p < ninthCutoff then
    farSingleSophieFourBinaryIndexList.all fun s => decide ((p - 1) % (4 * s) ≠ 0)
  else true

def pureCoreListCheck (Ms : List ℕ) : Bool :=
  Ms.all fun M => (List.range 28).all (pureCoreCellCheck M)

/-- The power-of-two exponents that can fit both exterior cutoffs. The lower
floor is checked separately because the division used here rounds down. -/
private def coreEighthExponents (base coef : ℕ) : List ℕ :=
  let lower := max 1 (eighthFloor / base).log2
  let upper := min 93 ((min eighthCutoff (ninthCutoff / coef + 1)) / base).log2
  List.range' lower (upper + 1 - lower)

private theorem eighth_exponent_mem {base coef a : ℕ}
    (hCoef : 0 < coef) (ha : 1 ≤ a) (haHi : a ≤ 93)
    (hLo : eighthFloor ≤ 2 ^ a * base - 1)
    (hHi : 2 ^ a * base - 1 < eighthCutoff)
    (hNext : coef * (2 ^ a * base - 1) - 1 < ninthCutoff) :
    a ∈ coreEighthExponents base coef := by
  have hBase : 0 < base := by
    by_contra! hz
    have hEq : base = 0 := by omega
    simp [hEq, eighthFloor] at hLo
  have hFloorProd : eighthFloor ≤ 2 ^ a * base := le_trans hLo (Nat.sub_le _ _)
  have hFloorDiv : eighthFloor / base ≤ 2 ^ a :=
    Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm base] using hFloorProd)
  have hFloorLog : (eighthFloor / base).log2 ≤ a := by
    by_cases hZero : eighthFloor / base = 0
    · simp [hZero]
    · exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
        ((Nat.log2_self_le hZero).trans hFloorDiv)
  have hCap : 2 ^ a * base ≤ eighthCutoff := by omega
  have hNextCap : coef * (2 ^ a * base - 1) ≤ ninthCutoff := by omega
  have hNextDiv : 2 ^ a * base - 1 ≤ ninthCutoff / coef :=
    (Nat.le_div_iff_mul_le hCoef).mpr (by simpa only [Nat.mul_comm coef] using hNextCap)
  have hNextProd : 2 ^ a * base ≤ ninthCutoff / coef + 1 := by omega
  have hPowCap : 2 ^ a ≤ (min eighthCutoff (ninthCutoff / coef + 1)) / base :=
    (Nat.le_div_iff_mul_le hBase).mpr (le_min hCap hNextProd)
  have hCapNe : min eighthCutoff (ninthCutoff / coef + 1) / base ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (Nat.pow_pos (by decide)) hPowCap)
  have hUpperLog := (Nat.le_log2 hCapNe).mpr hPowCap
  have hLower := max_le ha hFloorLog
  have hUpper := le_min haHi hUpperLog
  simp only [coreEighthExponents, List.mem_range'_1]
  exact ⟨hLower, by omega⟩

private def coreEighthCellCheck (M j k : ℕ) : Bool :=
  let base := 11 ^ j * M
  let coef := 2 * 11 ^ k
  (coreEighthExponents base coef).all fun a =>
    let w := coreCandidate a j M
    let y := ninthCandidate k w
    if eighthFloor ≤ w then
      farSingleSophieFourBinaryIndexList.all fun s =>
        if (y - 1) % (4 * s) = 0 then decide ((2 ^ (2 * s) + 1) % y ≠ 0) else true
    else true

def coreEighthListCheck (Ms : List ℕ) : Bool :=
  Ms.all fun M => (List.range 27).all fun j =>
    if 2 * (11 ^ j * M) ≤ eighthCutoff then
      (List.range 9).all (coreEighthCellCheck M j)
    else true

theorem core_eighth_list_check_of_chunks {Ms : List ℕ} {chunks : List (List ℕ)}
    (hCover : chunks.flatten = Ms)
    (hChecks : chunks.all coreEighthListCheck = true) : coreEighthListCheck Ms = true := by
  rw [← hCover]
  unfold coreEighthListCheck
  rw [List.all_flatten]
  exact hChecks

theorem result_of_pure_core_list_check {Ms : List ℕ} {s M j : ℕ}
    (hCheck : pureCoreListCheck Ms = true)
    (hs : s ∈ farSingleSophieFourBinaryIndexList) (hM : M ∈ Ms) (hj : j ≤ 27)
    (hLo : 5 < 2 * 11 ^ j * M - 1) (hHi : 2 * 11 ^ j * M - 1 < 18 * 10 ^ 28) :
    ¬ (4 * s) ∣ (2 * 11 ^ j * M - 1) - 1 := by
  have hCell := List.all_eq_true.mp (List.all_eq_true.mp hCheck M hM) j
    (List.mem_range.mpr (by omega : j < 28))
  have hLo' : 5 < coreCandidate 1 j M := by
    simpa only [coreCandidate, Nat.pow_one, Nat.mul_assoc] using hLo
  have hHi' : coreCandidate 1 j M < ninthCutoff := by
    simpa only [coreCandidate, ninthCutoff, Nat.pow_one, Nat.mul_assoc] using hHi
  rw [pureCoreCellCheck, if_pos ⟨hLo', hHi'⟩] at hCell
  have hRem := of_decide_eq_true (List.all_eq_true.mp hCell s hs)
  simpa only [Nat.dvd_iff_mod_eq_zero, coreCandidate, Nat.pow_one, Nat.mul_assoc] using hRem

theorem result_of_core_eighth_list_check {Ms : List ℕ} {s M a j k : ℕ}
    (hCheck : coreEighthListCheck Ms = true)
    (hs : s ∈ farSingleSophieFourBinaryIndexList) (hM : M ∈ Ms)
    (ha : 1 ≤ a) (haHi : a ≤ 93) (hj : j ≤ 26) (hk : k ≤ 8)
    (hLoW : 58922351164924629223 ≤ 2 ^ a * 11 ^ j * M - 1)
    (hHiW : 2 ^ a * 11 ^ j * M - 1 < 11 * 10 ^ 27)
    (hHiY : 2 * 11 ^ k * (2 ^ a * 11 ^ j * M - 1) - 1 < 18 * 10 ^ 28)
    (hOrder : (4 * s) ∣ (2 * 11 ^ k * (2 ^ a * 11 ^ j * M - 1) - 1) - 1) :
    ¬ (2 * 11 ^ k * (2 ^ a * 11 ^ j * M - 1) - 1) ∣ 2 ^ (2 * s) + 1 := by
  have hLoW' : eighthFloor ≤ coreCandidate a j M := by
    simpa only [coreCandidate, eighthFloor, Nat.mul_assoc] using hLoW
  have hHiW' : coreCandidate a j M < eighthCutoff := by
    simpa only [coreCandidate, eighthCutoff, Nat.mul_assoc] using hHiW
  have hHiY' : ninthCandidate k (coreCandidate a j M) < ninthCutoff := by
    simpa only [coreCandidate, ninthCandidate, ninthCutoff, Nat.mul_assoc] using hHiY
  have hOrder' : (ninthCandidate k (coreCandidate a j M) - 1) % (4 * s) = 0 := by
    simpa only [Nat.dvd_iff_mod_eq_zero, coreCandidate, ninthCandidate, Nat.mul_assoc] using hOrder
  have hTwo : 2 ≤ (2 : ℕ) ^ a := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hCap : 2 ^ a * (11 ^ j * M) ≤ eighthCutoff := by
    unfold coreCandidate at hHiW'
    omega
  have hBaseCap : 2 * (11 ^ j * M) ≤ eighthCutoff :=
    (Nat.mul_le_mul_right (11 ^ j * M) hTwo).trans hCap
  have hJ := List.all_eq_true.mp (List.all_eq_true.mp hCheck M hM) j
    (List.mem_range.mpr (by omega : j < 27))
  rw [if_pos hBaseCap] at hJ
  have hCell := List.all_eq_true.mp hJ k (List.mem_range.mpr (by omega : k < 9))
  have hMem := eighth_exponent_mem
    (Nat.mul_pos (by decide : 0 < (2 : ℕ)) (Nat.pow_pos (by decide : 0 < (11 : ℕ))))
    ha haHi hLoW' hHiW' hHiY'
  have hA := List.all_eq_true.mp hCell a hMem
  rw [if_pos hLoW'] at hA
  have hS := List.all_eq_true.mp hA s hs
  rw [if_pos hOrder'] at hS
  have hRem := of_decide_eq_true hS
  simpa only [Nat.dvd_iff_mod_eq_zero, coreCandidate, ninthCandidate, Nat.mul_assoc] using hRem

end OMA.Erdos1052Z11FarLateCoreOrderArithmetic
