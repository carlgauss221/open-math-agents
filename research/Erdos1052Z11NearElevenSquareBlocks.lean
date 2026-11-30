import Erdos1052Z11ElevenCubeBlockData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearElevenSquareBlocks

open private seedAt seed_quotient_step_of_floor from Erdos1052Z11ElevenSeedQuotientChain
open private seed_quotient_le from Erdos1052Z11ElevenCubeBlockData

set_option exponentiation.threshold 2048

/-- An odd square index gives the normalized first block and its next quotient.
The quotient is already larger than ten to the two-thousand-twentieth. -/
theorem near_eleven_square_blocks {q : ℕ} (hqOdd : Odd q) (hqLo : 191 ≤ q) :
    ∃ a b : ℕ, (1 + 11 ^ (2 * q ^ 2)) / 122 = a * b ∧
      5 * 10 ^ 395 < a ∧ 5 * 10 ^ 395 < b ∧
      (1 + 11 ^ (2 * q) = 122 * a) ∧
      (1 + 11 ^ (2 * q ^ 2) = (1 + 11 ^ (2 * q)) * b) ∧
      a ≤ 11 ^ (2 * q) ∧ b ≤ 11 ^ (2 * q ^ 2 - 2 * q) ∧ 10 ^ 2020 < b := by
  have hFloor : 122 * (5 * 10 ^ 395 : ℕ) < 11 ^ (2 * 191) := by decide +kernel
  have hqPos : 0 < q := by omega
  obtain ⟨a, haLarge, haRaw⟩ :=
    seed_quotient_step_of_floor (a := 1) (by decide) hqOdd (by decide) hqLo hFloor
  obtain ⟨b, hbLarge, hbRaw⟩ :=
    seed_quotient_step_of_floor (a := q) hqPos hqOdd (by decide) hqLo hFloor
  have ha : seedAt q = seedAt 1 * a := by simpa only [Nat.one_mul] using haRaw
  have haNorm : seedAt q = 122 * a := by simpa only [show seedAt 1 = 122 by decide] using ha
  have hb : seedAt (q ^ 2) = seedAt q * b := by simpa only [pow_two] using hbRaw
  have hProduct : seedAt (q ^ 2) / 122 = a * b := by
    rw [hb, haNorm, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 122)]
  have hqSquare : q ≤ q ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hqPos
  have haHi : a ≤ 11 ^ (2 * q) :=
    (seed_quotient_le (by omega : 1 ≤ q) ha).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have hbHi : b ≤ 11 ^ (2 * q ^ 2 - 2 * q) := seed_quotient_le hqSquare hb
  have hSeed : seedAt q ≤ (11 : ℕ) ^ (2 * q + 1) := by
    have hPos : 0 < (11 : ℕ) ^ (2 * q) := Nat.pow_pos (by decide)
    unfold seedAt
    rw [pow_succ]
    omega
  have hGrowth : q * 191 ≤ q ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left q hqLo
  have hSpan : 2 * q + 1 + 2020 ≤ 2 * q ^ 2 := by omega
  have hLower : seedAt q * 10 ^ 2020 < seedAt (q ^ 2) := calc
    _ ≤ (11 : ℕ) ^ (2 * q + 1) * 11 ^ 2020 :=
      Nat.mul_le_mul hSeed (Nat.pow_le_pow_left (by decide) _)
    _ = (11 : ℕ) ^ (2 * q + 1 + 2020) := (pow_add _ _ _).symm
    _ ≤ (11 : ℕ) ^ (2 * q ^ 2) := Nat.pow_le_pow_right (by decide) hSpan
    _ < seedAt (q ^ 2) := Nat.lt_add_of_pos_left Nat.zero_lt_one
  have hbStrong : 10 ^ 2020 < b := Nat.lt_of_mul_lt_mul_left (hb ▸ hLower)
  exact ⟨a, b, hProduct, haLarge, hbLarge, haNorm, hb, haHi, hbHi, hbStrong⟩

#print axioms near_eleven_square_blocks

end OMA.Erdos1052Z11NearElevenSquareBlocks
