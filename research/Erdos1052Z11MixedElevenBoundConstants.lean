import Erdos1052Z11RefinedElevenConstantsAtTwenty

namespace OMA.Erdos1052Z11MixedElevenBoundConstants

open OMA.Erdos1052Z11RefinedElevenConstantsAtTwenty
  (elevenScale eleven_scale_four_le eleven_scale_seed_le eleven_le_13078_of_power)

set_option exponentiation.threshold 60000

def mixedScale (m : Nat) : Nat := 1023 * (10 ^ 697 * 2 ^ (m - 382))

private theorem mixed_scale_5314_four_le : mixedScale 5314 ^ 4 ≤ (11 : Nat) ^ 13074 := by
  decide +kernel

private theorem mixed_scale_5314_seed_le :
    122 * (mixedScale 5314 ^ 6 * 10 ^ 503) ≤ (11 : Nat) ^ 13074 := by
  decide +kernel

/-- In each remaining binary case, either bound on the four denominators
limits the eleven exponent using its residue class. -/
theorem mixed_eleven_case_bounds {m e U J : Nat}
    (hm : m = 5314 ∨ m = 5318) (he : e % 4 = 2)
    (hSeed : 1 + 11 ^ e = 122 * (U * J)) (hJ : J ≤ 10 ^ 503)
    (hEither : (11 : Nat) ^ e < mixedScale m ^ 4 ∨ U < mixedScale m ^ 6) :
    (m = 5314 ∧ e ≤ 13070) ∨ (m = 5318 ∧ e ≤ 13078) := by
  have hPow {L C : Nat} (hL : L = mixedScale m)
      (hFour : L ^ 4 ≤ (11 : Nat) ^ C)
      (hSix : 122 * (L ^ 6 * 10 ^ 503) ≤ (11 : Nat) ^ C) : (11 : Nat) ^ e < 11 ^ C := by
    rw [← hL] at hEither
    rcases hEither with hA | hB
    · exact Nat.lt_of_lt_of_le hA hFour
    · calc
        _ < 1 + 11 ^ e := Nat.lt_add_of_pos_left (by decide)
        _ = 122 * (U * J) := hSeed
        _ ≤ 122 * (L ^ 6 * 10 ^ 503) :=
          Nat.mul_le_mul_left 122 (Nat.mul_le_mul (Nat.le_of_lt hB) hJ)
        _ ≤ _ := hSix
  rcases hm with hm | hm
  · have hPow := hPow (L := mixedScale 5314) (by rw [hm])
      mixed_scale_5314_four_le mixed_scale_5314_seed_le
    have heLt : e < 13074 := Nat.lt_of_not_ge fun h =>
      (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < (11 : Nat)) h)) hPow
    exact Or.inl ⟨hm, by omega⟩
  · have hL : elevenScale = mixedScale m := by rw [hm]; rfl
    exact Or.inr ⟨hm, eleven_le_13078_of_power (hPow hL eleven_scale_four_le eleven_scale_seed_le) he⟩

#print axioms mixed_eleven_case_bounds

end OMA.Erdos1052Z11MixedElevenBoundConstants
