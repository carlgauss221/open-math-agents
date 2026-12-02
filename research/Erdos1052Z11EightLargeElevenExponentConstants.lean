import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11EightLargeElevenExponentConstants

set_option exponentiation.threshold 270000

/-- The last exponent congruent to two modulo four allowed by the power bound. -/
def eightLargeElevenCap (close : Bool) : Nat → Nat
  | 1 => if close then 137594 else 136114
  | 2 => if close then 206218 else 203998
  | 3 => if close then 240530 else 237942
  | 4 => if close then 257686 else 254914
  | 5 => if close then 266262 else 263398
  | _ => 0

theorem eight_large_eleven_cap_exact (close : Bool) {j : Nat} (hjLo : 1 ≤ j) (hjHi : j ≤ 5) :
    let cap := eightLargeElevenCap close j
    let bound : Nat := 122 * 10 ^ (if close then 361 else 355) *
      (2047 * 10 ^ (if close then 555 else 549)) ^ (2 ^ 9 - 2 ^ (9 - j))
    cap % 4 = 2 ∧ (11 : Nat) ^ cap ≤ bound ∧ bound < (11 : Nat) ^ (cap + 4) := by
  have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl <;> cases close <;> decide +kernel

theorem eleven_exponent_le_of_eight_large (close : Bool) {e j : Nat}
    (he4 : e % 4 = 2) (hjLo : 1 ≤ j) (hjHi : j ≤ 5)
    (hPow : (11 : Nat) ^ e ≤ 122 * 10 ^ (if close then 361 else 355) *
      (2047 * 10 ^ (if close then 555 else 549)) ^ (2 ^ 9 - 2 ^ (9 - j))) :
    e ≤ eightLargeElevenCap close j := by
  have hExact := eight_large_eleven_cap_exact close hjLo hjHi
  have hCut := hExact.1
  apply Nat.le_of_not_gt
  intro hLarge
  have hAfter : eightLargeElevenCap close j + 4 ≤ e := by omega
  exact Nat.not_lt_of_ge
    (Nat.pow_le_pow_right (by decide : 0 < (11 : Nat)) hAfter)
    (Nat.lt_of_le_of_lt hPow hExact.2.2)

#print axioms eight_large_eleven_cap_exact
#print axioms eleven_exponent_le_of_eight_large

end OMA.Erdos1052Z11EightLargeElevenExponentConstants
