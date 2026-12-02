import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11NineSophieEarlyCleanResidues

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 10000

private def rawResidue (modulus a : ℕ) (sign : Bool) : ℕ :=
  (((2 : ℕ) ^ a % modulus + (if sign then 1 else modulus - 1)) ^ 2 + 1) % modulus

private def residueCheck (a : ℕ) (sign : Bool) : Bool :=
  let M : ℕ := 11 ^ 499
  let r := rawResidue M a sign
  decide (rawResidue 14641 a sign ∉ ([2, 10, 14639, 14631] : List ℕ) ∧
    (10 ^ 513 < r ∧ r + 10 ^ 513 < M))

private theorem all_checked :
    (List.range 750).all (fun i => residueCheck (1329 + i) false &&
      residueCheck (1329 + i) true) = true := by
  decide +kernel

private theorem gaps {u : ℕ} (huLo : 2657 ≤ u) (huHi : u ≤ 4156)
    (huOdd : Odd u) (sign : Bool) :
    ((((2 : ℕ) ^ ((u + 1) / 2) % 14641 + (if sign then 1 else 14640)) ^ 2 + 1) % 14641 ∉
      ([2, 10, 14639, 14631] : List ℕ)) ∧
    (let M : ℕ := 11 ^ 499
     let r := (((2 : ℕ) ^ ((u + 1) / 2) % M + (if sign then 1 else M - 1)) ^ 2 + 1) % M
     10 ^ 513 < r ∧ r + 10 ^ 513 < M) := by
  have hParity := Nat.odd_iff.mp huOdd
  let a := (u + 1) / 2
  let i := a - 1329
  have hi : i < 750 := by
    dsimp only [i, a]
    omega
  have hEq : 1329 + i = a := by
    dsimp only [i, a]
    omega
  have hBoth : (residueCheck (1329 + i) false && residueCheck (1329 + i) true) = true :=
    List.all_eq_true.mp all_checked i (List.mem_range.mpr hi)
  rw [hEq] at hBoth
  obtain ⟨hFalse, hTrue⟩ := Bool.and_eq_true_iff.mp hBoth
  have hRow : residueCheck a sign = true := by
    cases sign
    · exact hFalse
    · exact hTrue
  unfold residueCheck at hRow
  exact of_decide_eq_true hRow

/-- Neither sign yields one of the four small residues in the early window. -/
theorem sophie_early_clean_avoids_raw_residue {u : ℕ} (huLo : 2657 ≤ u) (huHi : u ≤ 4156)
    (huOdd : Odd u) (sign : Bool) :
    (((2 : ℕ) ^ ((u + 1) / 2) % 14641 + (if sign then 1 else 14640)) ^ 2 + 1) % 14641 ∉
      ([2, 10, 14639, 14631] : List ℕ) :=
  (gaps huLo huHi huOdd sign).1

/-- Both signs preserve the second-weight margin in the same window. -/
theorem sophie_early_clean_raw_second_weight_gap {u : ℕ} (huLo : 2657 ≤ u) (huHi : u ≤ 4156)
    (huOdd : Odd u) (sign : Bool) :
    let M : ℕ := 11 ^ 499
    let r := (((2 : ℕ) ^ ((u + 1) / 2) % M + (if sign then 1 else M - 1)) ^ 2 + 1) % M
    10 ^ 513 < r ∧ r + 10 ^ 513 < M :=
  (gaps huLo huHi huOdd sign).2

#print axioms sophie_early_clean_avoids_raw_residue
#print axioms sophie_early_clean_raw_second_weight_gap

end OMA.Erdos1052Z11NineSophieEarlyCleanResidues
