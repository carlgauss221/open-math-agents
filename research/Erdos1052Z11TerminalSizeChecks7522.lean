import Erdos1052Z11DividedLatticeDataEarly
import Mathlib.Data.Nat.Log

namespace OMA.Erdos1052Z11TerminalSizeChecks7522

open OMA.Erdos1052Z11DividedLatticeDataEarly
  (earlyTerminalSeedQuotient earlyTerminalOddPartCap earlyTerminalCorrectionProductCap)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 10000

def terminalWeightCut7522 : ℕ → ℕ
  | 3722 => 6436
  | 3746 => 6478
  | 3778 => 6534
  | _ => 0

def smallBinaryWeightCap7522 : ℕ → ℕ
  | 1 => 863
  | 2 => 734
  | 3 => 609
  | 4 => 480
  | 5 => 332
  | _ => 0

def binaryElevenCapForCount7522 (l : ℕ) : ℕ := 1168 + 43 * l

def smallElevenWeightCap7522 (w : ℕ) : ℕ :=
  Nat.log 11 ((2 ^ 14 * 10 ^ 503) / 2 ^ (7138 - w))

def terminalElevenWeightCap7522 (e w : ℕ) : ℕ :=
  Nat.log 11 (earlyTerminalOddPartCap e w)

def largeElevenWeightFloor7522 (e k j smallWeight terminalWeight : ℕ) : ℕ :=
  e - binaryElevenCapForCount7522 (k - j) - smallWeight - terminalWeight - (43 * j + 2)

private def checkWeight7522 (e k j w : ℕ) : Bool :=
  decide (earlyTerminalOddPartCap e w = 0 ∨
    earlyTerminalSeedQuotient e w + max (earlyTerminalCorrectionProductCap e w) 1 <
      11 ^ largeElevenWeightFloor7522 e k j
        (smallElevenWeightCap7522 w) (terminalElevenWeightCap7522 e w))

private def checkExponent7522 (e : ℕ) : Bool :=
  (List.range' 1 5).all fun k =>
    let first := 7138 - smallBinaryWeightCap7522 k
    (List.range' first (terminalWeightCut7522 e - first)).all fun w =>
      (List.range k).all fun j => checkWeight7522 e k j w

private theorem exponent_3722_checked : checkExponent7522 3722 = true := by decide +kernel

private theorem exponent_3746_checked : checkExponent7522 3746 = true := by decide +kernel

private theorem exponent_3778_checked : checkExponent7522 3778 = true := by decide +kernel

/-- The terminal correction cap and the forced high eleven power are incompatible
with the remaining successor weights at binary exponent 7522. -/
theorem terminal_size_check_7522 {e k j w : ℕ}
    (he : e = 3722 ∨ e = 3746 ∨ e = 3778) (hkLo : 1 ≤ k) (hkHi : k ≤ 5) (hj : j < k)
    (hwLo : 7138 - smallBinaryWeightCap7522 k ≤ w) (hwHi : w < terminalWeightCut7522 e) :
    earlyTerminalOddPartCap e w = 0 ∨
      earlyTerminalSeedQuotient e w + max (earlyTerminalCorrectionProductCap e w) 1 <
        11 ^ largeElevenWeightFloor7522 e k j
          (smallElevenWeightCap7522 w) (terminalElevenWeightCap7522 e w) := by
  have hExponent : checkExponent7522 e = true := by
    rcases he with rfl | rfl | rfl
    · exact exponent_3722_checked
    · exact exponent_3746_checked
    · exact exponent_3778_checked
  have hKMem : k ∈ List.range' 1 5 := List.mem_range'_1.mpr ⟨hkLo, by omega⟩
  have hWMem : w ∈ List.range' (7138 - smallBinaryWeightCap7522 k)
      (terminalWeightCut7522 e - (7138 - smallBinaryWeightCap7522 k)) :=
    List.mem_range'_1.mpr ⟨hwLo, by omega⟩
  have hJMem : j ∈ List.range k := List.mem_range.mpr hj
  have hKChecked := List.all_eq_true.mp hExponent k hKMem
  have hWChecked := List.all_eq_true.mp hKChecked w hWMem
  exact of_decide_eq_true (List.all_eq_true.mp hWChecked j hJMem)

#print axioms terminal_size_check_7522

end OMA.Erdos1052Z11TerminalSizeChecks7522
