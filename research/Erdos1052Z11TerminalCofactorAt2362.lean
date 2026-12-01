import Erdos1052Z11OddPartBoundsAt2362

namespace OMA.Erdos1052Z11TerminalCofactorAt2362

open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362)
open OMA.Erdos1052Z11ElevenTerminalOddPart (complement_eq_of_large_supplier)

set_option maxRecDepth 16000
set_option exponentiation.threshold 9000

private theorem eleven_seed_lt_successor_cutoff_sq :
    elevenSeed2362 < (2 ^ 4083 - 1) ^ 2 := by
  decide +kernel

/-- Above the square-root cutoff the residue modulo the supplied prime
determines the eleven seed's complementary factor. -/
theorem eleven_terminal_cofactor_at_2362 {r y w q : ℕ}
    (hrEq : r + 1 = 2 ^ w * q) (hq : 2 ^ (4083 - w) ≤ q)
    (hrNot : ¬ r ∣ elevenSeed2362) (hry : r < y) (hyPrime : y.Prime)
    (hrDvd : r ∣ y + 1) (hySeed : y ∣ elevenSeed2362) :
    let d := r - elevenSeed2362 % r
    d < r ∧ elevenSeed2362 = y * d ∧
      ∀ p : ℕ, p.Prime → p ∣ elevenSeed2362 → p ≠ y → p < r := by
  have hPow : (2 : ℕ) ^ 4083 ≤ r + 1 := calc
    _ ≤ 2 ^ (w + (4083 - w)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2 ^ w * 2 ^ (4083 - w) := pow_add _ _ _
    _ ≤ 2 ^ w * q := Nat.mul_le_mul_left _ hq
    _ = _ := hrEq.symm
  have hRLo : (2 : ℕ) ^ 4083 - 1 ≤ r := by omega
  have hRPos : 0 < r := (by decide +kernel : 0 < (2 : ℕ) ^ 4083 - 1).trans_le hRLo
  have hSquare : elevenSeed2362 < r * r := eleven_seed_lt_successor_cutoff_sq.trans_le
    (by simpa only [pow_two] using Nat.mul_le_mul hRLo hRLo)
  have hResidue : 0 < elevenSeed2362 % r :=
    Nat.pos_of_ne_zero fun hZero => hrNot (Nat.dvd_of_mod_eq_zero hZero)
  obtain ⟨d, hY⟩ := hySeed
  have hComp := complement_eq_of_large_supplier hRPos hResidue hSquare hry hrDvd hY
  have hdLt : d < r := by omega
  rw [← hComp]
  refine ⟨hdLt, hY, ?_⟩
  intro p hp hpDvd hpNe
  rw [hY] at hpDvd
  have hpD : p ∣ d := (hp.dvd_mul.mp hpDvd).resolve_left
    fun hpy => hpNe ((Nat.prime_dvd_prime_iff_eq hp hyPrime).mp hpy)
  have hdPos : 0 < d := by
    rw [hComp]
    exact Nat.sub_pos_of_lt (Nat.mod_lt _ hRPos)
  exact (Nat.le_of_dvd hdPos hpD).trans_lt hdLt

#print axioms eleven_terminal_cofactor_at_2362

end OMA.Erdos1052Z11TerminalCofactorAt2362
