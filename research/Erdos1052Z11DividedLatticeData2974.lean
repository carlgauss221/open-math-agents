import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Basic

namespace OMA.Erdos1052Z11DividedLatticeData2974

def dividedElevenSeed2974 : ℕ := (1 + 11 ^ 2974) / 122

def terminalSeedQuotient2974 (w : ℕ) : ℕ := dividedElevenSeed2974 / 2 ^ w

def terminalSeedRemainder2974 (w : ℕ) : ℕ := dividedElevenSeed2974 % 2 ^ w

def terminalOddPartCap2974 (w : ℕ) : ℕ :=
  (2 * dividedElevenSeed2974 / (2 ^ w - terminalSeedRemainder2974 w) + 1) / 2 ^ w

def terminalCorrectionProductCap2974 (w : ℕ) : ℕ :=
  4 * dividedElevenSeed2974 / (2 ^ w) ^ 2 + terminalOddPartCap2974 w

def terminalWeightFloor2974 : ℕ → ℕ
  | 1 => 4067
  | 2 => 4196
  | 3 => 4321
  | 4 => 4450
  | 5 => 4598
  | _ => 0

def binaryElevenCapForCount2974 : ℕ → ℕ
  | 1 => 848
  | 2 => 936
  | 3 => 978
  | 4 => 1021
  | 5 => 1065
  | _ => 0

def smallElevenSeedProductCap2974 (j : ℕ) : ℕ := 10 ^ (45 * j)

def minimumLargeElevenWeightCap2974 : ℕ → ℕ
  | 0 => 2
  | 1 => 45
  | 2 => 88
  | 3 => 131
  | 4 => 174
  | _ => 0

def largeElevenWeightFloor2974 (k j smallWeight terminalWeight : ℕ) : ℕ :=
  2974 - binaryElevenCapForCount2974 (k - j) - smallWeight - terminalWeight -
    minimumLargeElevenWeightCap2974 j

def terminalCorrectionResidue2974 (w lo : ℕ) : ℕ :=
  (11 ^ lo - terminalSeedQuotient2974 w % 11 ^ lo) % 11 ^ lo

def terminalDividedQuotient2974 (w lo : ℕ) : ℕ :=
  (terminalSeedQuotient2974 w + terminalCorrectionResidue2974 w lo) / 11 ^ lo

def centeredTerminalResidue2974 (x : ℤ) (modulus : ℕ) : ℤ :=
  let residue := x % (modulus : ℤ)
  if 2 * residue ≤ modulus then residue else residue - modulus

structure DividedTerminalInterval2974 where
  first : ℕ
  last : ℕ
  multiplier : ℕ

structure DividedTerminalBand2974 where
  first : ℕ
  last : ℕ
  intervals : Option (List DividedTerminalInterval2974)

structure DividedTerminalWeightRow2974 where
  weight : ℕ
  smallElevenCap : ℕ
  terminalElevenCap : ℕ
  bands : List DividedTerminalBand2974

end OMA.Erdos1052Z11DividedLatticeData2974
