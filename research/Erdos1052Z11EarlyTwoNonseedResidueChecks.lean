namespace OMA.Erdos1052Z11EarlyTwoNonseedResidueChecks

set_option exponentiation.threshold 5000

/-- The three normalized eleven seeds have residues in the indicated
interior interval modulo `2 ^ 1200`. -/
theorem early_two_nonseed_residues {e : Nat} (he : e = 1138 ∨ e = 1214 ∨ e = 1294) :
    let Y : Nat := (1 + 11 ^ e) / 122
    64 * Y ≤ 2 ^ (3598 + 950) ∧
      2 ^ 950 < Y % 2 ^ 1200 ∧ Y % 2 ^ 1200 + 2 ^ 950 < 2 ^ 1200 := by
  rcases he with rfl | rfl | rfl <;> decide +kernel

/-- Each exponent lies in the range of the residue bounds and yields the
same upper bound for the later supplier weight. -/
theorem early_two_nonseed_exponent_caps {e : Nat} (he : e = 1138 ∨ e = 1214 ∨ e = 1294) :
    838 ≤ e ∧ e < 5154 ∧ 7 * e / 4 - 15 ≤ 2249 := by
  rcases he with rfl | rfl | rfl <;> decide +kernel

#print axioms early_two_nonseed_residues
#print axioms early_two_nonseed_exponent_caps

end OMA.Erdos1052Z11EarlyTwoNonseedResidueChecks
