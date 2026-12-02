import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11EightLargeBinaryExponentConstants

set_option exponentiation.threshold 160000

def eightLargeBinaryCut (close : Bool) : Nat → Nat
  | 1 | 2 | 3 => if close then 236094 else 233546
  | 4 => if close then 239534 else 236954
  | 5 => if close then 318666 else 315238
  | _ => 0

def eightLargeBinarySmallWeight (close : Bool) : Nat :=
  if close then 1211 else 1191

def eightLargeBinaryTailWeight (close : Bool) : Nat :=
  if close then 59349 else 58711

def eightLargeBinaryCap (close : Bool) (j : Nat) : Nat :=
  eightLargeBinaryCut close j - 4

private theorem binary_weight_parameters (close : Bool) :
    let M : Nat := 10 ^ (if close then 361 else 355)
    let L : Nat := 2047 * 10 ^ (if close then 555 else 549)
    2046 * (10 ^ 194 * M) < L ∧
      2 ^ 12 * M < 2 ^ (eightLargeBinarySmallWeight close + 1) ∧
      L ^ 32 + 1 < 2 ^ (eightLargeBinaryTailWeight close + 1) := by
  cases close <;> decide +kernel

private theorem binary_cut_seed_bound (close : Bool) {j : Nat}
    (hCut : eightLargeBinaryCut close 1 ≤ eightLargeBinaryCut close j) :
    let M : Nat := 10 ^ (if close then 361 else 355)
    let L : Nat := 2047 * 10 ^ (if close then 555 else 549)
    5 * (M * L ^ 31 * L ^ 32) < 2 ^ (2 * (eightLargeBinaryCut close j / 4)) := by
  have hFirst :
      let M : Nat := 10 ^ (if close then 361 else 355)
      let L : Nat := 2047 * 10 ^ (if close then 555 else 549)
      5 * (M * L ^ 31 * L ^ 32) < 2 ^ (2 * (eightLargeBinaryCut close 1 / 4)) := by
    cases close <;> decide +kernel
  have hExponent : 2 * (eightLargeBinaryCut close 1 / 4) ≤
      2 * (eightLargeBinaryCut close j / 4) := by omega
  exact Nat.lt_of_lt_of_le hFirst (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hExponent)

theorem eight_large_binary_cut_parameters (close : Bool) {j : Nat}
    (hjLo : 1 ≤ j) (hjHi : j ≤ 5) :
    let M : Nat := 10 ^ (if close then 361 else 355)
    let L : Nat := 2047 * 10 ^ (if close then 555 else 549)
    let smallW := eightLargeBinarySmallWeight close
    let K := eightLargeBinaryTailWeight close
    let C := 386 + smallW
    let cut := eightLargeBinaryCut close j
    2046 * (10 ^ 194 * M) < L ∧
      2 ^ 12 * M < 2 ^ (smallW + 1) ∧
      L ^ 32 + 1 < 2 ^ (K + 1) ∧
      C + j * K < cut ∧
      C + (j - 1) * K + (cut / 4 + 6) ≤ cut ∧
      K < cut ∧
      5006 ≤ cut ∧
      5 * (M * L ^ 31 * L ^ 32) < 2 ^ (2 * (cut / 4)) ∧
      cut % 4 = 2 := by
  have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  have hFirstCut : eightLargeBinaryCut close 1 ≤ eightLargeBinaryCut close j := by
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> cases close <;> decide +kernel
  have hWeights := binary_weight_parameters close
  have hSeed := binary_cut_seed_bound close hFirstCut
  rcases hj with rfl | rfl | rfl | rfl | rfl <;> cases close <;>
    exact ⟨hWeights.1, hWeights.2.1, hWeights.2.2, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, hSeed, by decide +kernel⟩

#print axioms eight_large_binary_cut_parameters

end OMA.Erdos1052Z11EightLargeBinaryExponentConstants
