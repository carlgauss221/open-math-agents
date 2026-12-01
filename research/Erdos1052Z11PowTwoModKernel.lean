namespace OMA.Erdos1052Z11PowTwoMod

/-- Apply modular squaring, forcing each remainder before the next step. -/
def powTwoMod (q : Nat) : Nat → Nat → Nat
  | 0, r => r
  | k + 1, r =>
    match (r * r) % q with
    | 0 => 0
    | v + 1 => powTwoMod q k (v + 1)

private theorem pow_two_mod_zero_residue (q k : Nat) : powTwoMod q k 0 = 0 := by
  cases k <;> simp [powTwoMod]

theorem pow_two_mod_succ (q k r : Nat) :
    powTwoMod q (k + 1) r = powTwoMod q k ((r * r) % q) := by
  cases h : (r * r) % q with
  | zero => simp only [powTwoMod, h, pow_two_mod_zero_residue]
  | succ v => simp only [powTwoMod, h]

theorem pow_two_mod_add (q k l r : Nat) :
    powTwoMod q (k + l) r = powTwoMod q l (powTwoMod q k r) := by
  induction k generalizing r with
  | zero => simp only [Nat.zero_add, powTwoMod]
  | succ k ih =>
    rw [Nat.succ_add, pow_two_mod_succ q (k + l) r, pow_two_mod_succ q k r, ih]

theorem pow_two_mod_join {q k l start mid finish : Nat}
    (hLeft : powTwoMod q k start = mid) (hRight : powTwoMod q l mid = finish) :
    powTwoMod q (k + l) start = finish := by
  rw [pow_two_mod_add, hLeft, hRight]

theorem pow_two_mod_join_at {q total k l start mid finish : Nat}
    (hSteps : total = k + l)
    (hLeft : powTwoMod q k start = mid) (hRight : powTwoMod q l mid = finish) :
    powTwoMod q total start = finish := by
  rw [hSteps]
  exact pow_two_mod_join hLeft hRight

end OMA.Erdos1052Z11PowTwoMod
