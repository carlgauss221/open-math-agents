namespace OMA.Erdos1052Z11NineTwoNonseedRelativeBinaryCheck

/-- Verify the chosen binary power and the gap to the next multiple of four times that power. -/
def relativeBinaryGapCheck (t B : Nat) : Bool :=
  let q := (11 : Nat) ^ t
  let w := (2 : Nat) ^ B
  let M := 4 * w
  let gap := M - q ^ 2 % M
  decide (6 ≤ B ∧ (2 : Nat) ^ (B - 6) ≤ q ∧ q ^ 2 + 123 < (gap - 123) * (w - 1))

end OMA.Erdos1052Z11NineTwoNonseedRelativeBinaryCheck
