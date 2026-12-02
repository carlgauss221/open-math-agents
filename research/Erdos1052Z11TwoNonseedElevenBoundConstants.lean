import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11TwoNonseedElevenBoundConstants

set_option maxRecDepth 18000
set_option exponentiation.threshold 15000

/-- The scale after removing 382 powers of two from the known denominator. -/
def twoNonseedDenominatorScale (m : ℕ) : ℕ := 1023 * (10 ^ 697 * 2 ^ (m - 382))

/-- The normalized eleven seed has one large factor. Its fixed cofactor bound
and the denominator scale give three exact exponent bounds. -/
theorem eleven_cases_of_one_support_bound {m e y s : ℕ}
    (hm : m = 5314 ∨ m = 5318 ∨ m = 7522) (he : e % 4 = 2)
    (hSeed : 1 + 11 ^ e = 122 * (y * s)) (hs : s ≤ 10 ^ 503)
    (hEither : 11 ^ e < twoNonseedDenominatorScale m ^ 4 ∨ y < twoNonseedDenominatorScale m ^ 4) :
    (m = 5314 ∧ e ≤ 8874) ∨ (m = 5318 ∧ e ≤ 8878) ∨ (m = 7522 ∧ e ≤ 11426) := by
  have hSize : 11 ^ e ≤ 122 * 10 ^ 503 * twoNonseedDenominatorScale m ^ 4 := by
    rcases hEither with hPow | hSupport
    · exact hPow.le.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < (122 : ℕ)) (Nat.pow_pos (by decide))))
    · calc
        11 ^ e ≤ 1 + 11 ^ e := by omega
        _ = 122 * (y * s) := hSeed
        _ ≤ 122 * (twoNonseedDenominatorScale m ^ 4 * 10 ^ 503) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hSupport.le hs)
        _ = 122 * 10 ^ 503 * twoNonseedDenominatorScale m ^ 4 := by ac_rfl
  have bound {c : ℕ} (hc : 122 * 10 ^ 503 * twoNonseedDenominatorScale m ^ 4 < 11 ^ c) :
      e < c := by
    by_contra! hContra
    exact (hSize.trans_lt hc).not_ge (Nat.pow_le_pow_right (by decide) hContra)
  rcases hm with rfl | rfl | rfl
  · have he' := bound (c := 8878) (by decide +kernel)
    exact Or.inl ⟨rfl, by omega⟩
  · have he' := bound (c := 8882) (by decide +kernel)
    exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  · have he' := bound (c := 11430) (by decide +kernel)
    exact Or.inr (Or.inr ⟨rfl, by omega⟩)

#print axioms eleven_cases_of_one_support_bound

end OMA.Erdos1052Z11TwoNonseedElevenBoundConstants
