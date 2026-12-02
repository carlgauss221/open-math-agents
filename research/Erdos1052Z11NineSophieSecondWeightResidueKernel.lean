import Erdos1052Z11NearPrimeElevenPeriodicRows
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieSecondWeightResidues

open private powMod powMod_eq from Erdos1052Z11NearPrimeElevenPeriodicRows

set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000

private def scanModulus : ℕ := 0x4c724ae2bc8e4e1dc8153e48349f6ae706edd83ff8d284e1d6676de514a35b0f9971598a489d08a8a92e57808fafeaf88b62358db5b9d5c1994e36864066cd1988f273deaebada58489ac3d5b7902ea2ccc472f16c3828e1dca47330c6f55d454994b4f6970be5fc82771ccffb026f29e6e583ee166ce52a77fce98a949d20bbfecdec744fb0f31ae7b4be0a45294416cb28d530ce4b6b7a057f9504b084805fbaeabc98270fa86ac7eb434b3436717e609d4341781f37d37168ccfa506aeb9dbc8a79d90a59368653f5ade277e658cdf8a21f02548f28f3
private def scanMargin : ℕ := 0x11be008da4f9236387f7eb369eb646f36c37ee47e24581fe8d2b88724c2e6015d0e80a4dcbc216f8e91cadea998c2007fa9c4b4caeef9a594c9bdb9e1b1389afb6fa7d841db0fdc6d3ffa1b6cd37c6748bde4cd19a95b33cfd2f505d7552d7a1f2862743f50a528517799b48050ac9916c1d55ea38fd0ff68c8c3a832c59f2d0c81324969e9a7e1ea5b9bd4c49caf78780fdc41b00a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem scan_modulus_eq : scanModulus = (11 : ℕ) ^ 499 := by decide +kernel
private theorem scan_margin_eq : scanMargin = (10 : ℕ) ^ 513 := by decide +kernel

private def rawResidue (modulus r : ℕ) (sign : Bool) : ℕ :=
  ((r + (if sign then 1 else modulus - 1)) ^ 2 + 1) % modulus

private def scanRow (modulus margin r : ℕ) : Bool :=
  let plus := rawResidue modulus r true
  let minus := rawResidue modulus r false
  decide (margin < plus ∧ plus + margin < modulus) &&
    decide (margin < minus ∧ minus + margin < modulus)

private def scanRun (modulus margin : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, r => scanRow modulus margin r && scanRun modulus margin n ((2 * r) % modulus)

private def scanWindow (modulus margin start length : ℕ) : Bool :=
  scanRun modulus margin length (powMod 2 modulus start)

private theorem next_residue (modulus a : ℕ) :
    (2 * ((2 : ℕ) ^ a % modulus)) % modulus = (2 : ℕ) ^ (a + 1) % modulus := by
  have h := Nat.ModEq.mul_left 2 (Nat.mod_modEq ((2 : ℕ) ^ a) modulus)
  rw [pow_succ, Nat.mul_comm ((2 : ℕ) ^ a) 2]
  exact h

private theorem row_of_scan_window {modulus margin start length i : ℕ}
    (hWindow : scanWindow modulus margin start length = true) (hi : i < length) :
    scanRow modulus margin ((2 : ℕ) ^ (start + i) % modulus) = true := by
  induction length generalizing start i with
  | zero => omega
  | succ length ih =>
    rw [scanWindow, powMod_eq, scanRun] at hWindow
    obtain ⟨hFirst, hTail⟩ := Bool.and_eq_true_iff.mp hWindow
    cases i with
    | zero => simpa only [Nat.add_zero] using hFirst
    | succ i =>
      have hRest : scanWindow modulus margin (start + 1) length = true := by
        rw [scanWindow, powMod_eq, ← next_residue]
        exact hTail
      have hNext := ih (start := start + 1) (i := i) hRest (by omega)
      rwa [show start + 1 + i = start + (i + 1) by omega] at hNext

private theorem gap_of_scan_row {modulus margin r : ℕ}
    (hRow : scanRow modulus margin r = true) (sign : Bool) :
    margin < rawResidue modulus r sign ∧ rawResidue modulus r sign + margin < modulus := by
  obtain ⟨hPlus, hMinus⟩ := Bool.and_eq_true_iff.mp hRow
  cases sign
  · exact of_decide_eq_true hMinus
  · exact of_decide_eq_true hPlus

def sophieSecondWeightWindow (start length : ℕ) : Bool :=
  scanWindow scanModulus scanMargin start length

def sophieSecondWeightBatch (batch : ℕ) : Bool :=
  (List.range (min 12 (94 - 12 * batch))).all fun i =>
    sophieSecondWeightWindow (4912 + 512 * (12 * batch + i)) 512

/-- A checked window gives the margin at its chosen exponent for either sign. -/
theorem sophie_second_weight_gap_of_window {start length i : ℕ}
    (hWindow : sophieSecondWeightWindow start length = true) (hi : i < length) (sign : Bool) :
    let M : ℕ := 11 ^ 499
    let r := (((2 : ℕ) ^ (start + i) % M + (if sign then 1 else M - 1)) ^ 2 + 1) % M
    10 ^ 513 < r ∧ r + 10 ^ 513 < M := by
  have hRow := row_of_scan_window (modulus := scanModulus) (margin := scanMargin) hWindow hi
  have hGap := gap_of_scan_row hRow sign
  rw [scan_modulus_eq, scan_margin_eq] at hGap
  exact hGap

#print axioms sophie_second_weight_gap_of_window

end OMA.Erdos1052Z11NineSophieSecondWeightResidues
