import Erdos1052Z11NineTenLargeElevenExponentConstants

namespace OMA.Erdos1052Z11NineTenLargeBinaryConstants

open OMA.Erdos1052Z11NineTenLargeElevenExponentConstants
  (nineTenLargeSmallExponent nineTenLargeRankScale)

set_option exponentiation.threshold 400000

def nineTenLargeHighElevenLower (close : Bool) (g : Nat) : Nat :=
  if g = 9 then (if close then 15786 else 15138) else (if close then 28818 else 27530)

def nineTenLargeBinaryCut (close : Bool) (g : Nat) : Nat :=
  if g = 9 then (if close then 213674 else 204886) else (if close then 394350 else 376630)

def nineTenLargeBinarySmallWeight (close : Bool) (g : Nat) : Nat :=
  if g = 9 then (if close then 1060 else 990) else (if close then 910 else 840)

def nineTenLargeElevenTailLog (close : Bool) (g : Nat) : Nat :=
  if g = 9 then (if close then 54589 else 52348) else (if close then 99673 else 95217)

def nineTenLargeFullWeight (close : Bool) (g : Nat) : Nat :=
  if g = 9 then (if close then 107495 else 103100) else (if close then 197834 else 188974)

def nineTenLargeRestWeight (close : Bool) (g : Nat) : Nat :=
  if g = 9 then (if close then 105788 else 101463) else (if close then 196275 else 187485)

def nineTenLargeTwoWeight (close : Bool) (g : Nat) : Nat :=
  if g = 9 then (if close then 102374 else 98189) else (if close then 193159 else 184509)

theorem nine_ten_large_binary_parameters (close : Bool) {g : Nat} (hg : g = 9 ∨ g = 10) :
    let d := g - 3
    let M : Nat := 10 ^ nineTenLargeSmallExponent close g
    let L := nineTenLargeRankScale close g
    let e0 := nineTenLargeHighElevenLower close g
    let cut := nineTenLargeBinaryCut close g
    let small := nineTenLargeBinarySmallWeight close g
    let ell := nineTenLargeElevenTailLog close g
    let full := nineTenLargeFullWeight close g
    let rest := nineTenLargeRestWeight close g
    let two := nineTenLargeTwoWeight close g
    let o := 378 + g + small
    2 * (2 ^ (d + 5) - 1) * (10 ^ 194 * M) < L ∧
      2 ^ (20 - g) * M < 2 ^ (small + 1) ∧
      L ^ (2 ^ (d - 1)) ≤ 11 ^ e0 ∧
      (1 + 11 ^ (e0 - 4)) / 122 < 2 ^ (ell + 1) ∧
      L ^ (2 ^ (d - 1)) ≤ 2 ^ cut ∧
      5006 ≤ cut ∧
      2 ^ d * L ^ (2 ^ d - 2 ^ (d - d)) < 2 ^ (full + 1) ∧
      2 ^ (d - 1) * L ^ (2 ^ d - 2 ^ (d - (d - 1))) < 2 ^ (rest + 1) ∧
      2 ^ (d - 2) * L ^ (2 ^ d - 2 ^ (d - (d - 2))) < 2 ^ (two + 1) ∧
      o + full < cut ∧
      o + rest + (cut / 4 + 6) ≤ cut ∧
      o + rest + ell < cut ∧
      o + two + (cut / 2 + 9) < cut ∧
      o + two + (cut / 4 + 5 + ell) < cut ∧
      5 * (M * L ^ (2 ^ d - 2)) < 2 ^ (2 * (cut / 4)) ∧
      cut % 4 = 2 ∧
      e0 % 4 = 2 ∧
      e0 ≤ 28818 ∧
      small ≤ 1060 ∧
      202258 < cut := by
  rcases hg with rfl | rfl <;> cases close <;> decide +kernel

#print axioms nine_ten_large_binary_parameters

end OMA.Erdos1052Z11NineTenLargeBinaryConstants
