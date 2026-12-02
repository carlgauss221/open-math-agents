import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11CompositeElevenExponentConstantsAtTwenty

set_option exponentiation.threshold 500000

def compositeElevenSmallExponent (close : Bool) : Nat → Nat
  | 8 => if close then 361 else 355
  | 9 => if close then 310 else 295
  | _ => 0

def compositeElevenRankScale (close : Bool) (g : Nat) : Nat :=
  (2 ^ (g + 3) - 1) * 10 ^ (194 + compositeElevenSmallExponent close g)

def compositeElevenExponentCap (close : Bool) : Nat → Nat → Nat
  | 8, 2 => if close then 209106 else 206890
  | 8, 3 => if close then 243418 else 240830
  | 9, 1 => if close then 252754 else 245366
  | 9, 2 => if close then 377538 else 366462
  | 9, 3 => if close then 439930 else 427010
  | 9, 4 => if close then 471126 else 457286
  | 9, 5 => if close then 486726 else 472422
  | _, _ => 0

/-- The rank scale and the two alternatives for the eleven power fit
below the next possible exponent congruent to two modulo four. -/
theorem composite_eleven_exponent_parameters (close : Bool) {g k : Nat}
    (hg : (g = 8 ∧ 2 ≤ k ∧ k ≤ 3) ∨ (g = 9 ∧ 1 ≤ k ∧ k ≤ 5)) :
    let M : Nat := 10 ^ compositeElevenSmallExponent close g
    let L := compositeElevenRankScale close g
    let cap := compositeElevenExponentCap close g k
    2 * (2 ^ (g + 2) - 1) * (10 ^ 194 * M) < L ∧
      cap % 4 = 2 ∧
      L ^ (2 ^ g) < (11 : Nat) ^ (cap + 4) ∧
      122 * M * 10 ^ 3010 * L ^ (2 ^ (g + 1) - 2 ^ (g + 1 - k)) < (11 : Nat) ^ (cap + 4) := by
  rcases hg with ⟨rfl, hLo, hHi⟩ | ⟨rfl, hLo, hHi⟩
  · have hk : k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl <;> cases close <;> decide +kernel
  · have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> cases close <;> decide +kernel

#print axioms composite_eleven_exponent_parameters

end OMA.Erdos1052Z11CompositeElevenExponentConstantsAtTwenty
