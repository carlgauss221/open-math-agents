import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11NineSophieCompanionBinaryResidue

set_option exponentiation.threshold 3500

/-- Both companion factors have the same binary residue and are at least
half the leading power of two. -/
theorem nine_sophie_companion_binary_residue {u : ℕ} (hu : 9823 ≤ u) (sign : Bool) :
    let R : ℕ := if sign then 2 ^ u + 1 + 2 ^ ((u + 1) / 2)
      else 2 ^ u + 1 - 2 ^ ((u + 1) / 2)
    2 ^ (u - 1) ≤ R ∧ R % 2 ^ 3440 = 1 := by
  dsimp only
  let k := (u + 1) / 2
  have hk : k ≤ u - 1 := by dsimp [k]; omega
  have hkLow : 3440 ≤ k := by dsimp [k]; omega
  have huLow : 3440 ≤ u := hkLow.trans (hk.trans (Nat.sub_le u 1))
  have hkPow : (2 : ℕ) ^ k ≤ 2 ^ (u - 1) := Nat.pow_le_pow_right (by decide) hk
  have hSucc : u - 1 + 1 = u := by omega
  have hDouble : (2 : ℕ) ^ u = 2 ^ (u - 1) + 2 ^ (u - 1) := calc
    _ = (2 : ℕ) ^ (u - 1 + 1) := congrArg (fun a => (2 : ℕ) ^ a) hSucc.symm
    _ = _ := by rw [Nat.pow_succ, Nat.mul_two]
  have hPlusLower : (2 : ℕ) ^ (u - 1) ≤ 2 ^ u + 1 + 2 ^ k := calc
    _ ≤ (2 : ℕ) ^ u := Nat.pow_le_pow_right (by decide) (Nat.sub_le u 1)
    _ ≤ (2 : ℕ) ^ u + 1 := Nat.le_add_right _ _
    _ ≤ _ := Nat.le_add_right _ _
  have hMinusLower : (2 : ℕ) ^ (u - 1) ≤ 2 ^ u + 1 - 2 ^ k := by omega
  have hkLe : (2 : ℕ) ^ k ≤ 2 ^ u + 1 := by omega
  let M := (2 : ℕ) ^ 3440
  have hM : 1 < M := Nat.one_lt_pow (by decide) (by decide)
  have huMod : 2 ^ u ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 huLow)
  have hkMod : 2 ^ k ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 hkLow)
  have hBase : 2 ^ u + 1 ≡ 1 [MOD M] := by
    simpa only [Nat.zero_add] using huMod.add_right 1
  cases sign
  · have hSum : (2 ^ u + 1 - 2 ^ k) + 2 ^ k ≡ 1 + 0 [MOD M] := by
      rw [Nat.sub_add_cancel hkLe, Nat.add_zero]
      exact hBase
    have hResidue := hkMod.add_right_cancel hSum
    exact ⟨hMinusLower, Eq.trans hResidue (Nat.mod_eq_of_lt hM)⟩
  · have hResidue : 2 ^ u + 1 + 2 ^ k ≡ 1 [MOD M] := by
      simpa only [Nat.add_zero] using hBase.add hkMod
    exact ⟨hPlusLower, Eq.trans hResidue (Nat.mod_eq_of_lt hM)⟩

#print axioms nine_sophie_companion_binary_residue

end OMA.Erdos1052Z11NineSophieCompanionBinaryResidue
