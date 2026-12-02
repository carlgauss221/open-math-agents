import Erdos1052Z11NearNinePrimeHalfIndexProduct
import Erdos1052Z11ElevenGcdResidueCheck
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearPrimeSeedsCheck

open OMA.Erdos1052Z11ElevenGcdResidueCheck
  (evenSeedGcdResidueCheck even_seed_not_dvd_of_gcd_residue_check)
open OMA.Erdos1052Z11NearNinePrimeHalfIndexProduct
  (nearNinePrimeHalfIndexProduct odd_near_nine_prime_half_index_product
    near_nine_prime_half_index_dvd_product)
open private squarePower from Erdos1052PrimeIndexCertificates

/-- Reuse the same greatest common divisor and exponent bound for both seed checks. -/
def nearPrimeSeedsCheckWithFuel (fuel q : ℕ) : Bool :=
  if q % 4 = 1 then
    let g := Nat.gcd ((q - 1) / 4) nearNinePrimeHalfIndexProduct
    if g = 1 then true else
      decide (2 * g < 2 ^ fuel) &&
        (decide ((squarePower q 2 fuel (2 * g) + 1) % q ≠ 0) &&
          decide ((squarePower q 11 fuel (2 * g) + 1) % q ≠ 0))
  else true

def nearPrimeSeedsCheck (q : ℕ) : Bool := nearPrimeSeedsCheckWithFuel 70 q

private theorem near_prime_seeds_check_eq (fuel q : ℕ) : nearPrimeSeedsCheckWithFuel fuel q =
    (evenSeedGcdResidueCheck 2 fuel nearNinePrimeHalfIndexProduct q &&
      evenSeedGcdResidueCheck 11 fuel nearNinePrimeHalfIndexProduct q) := by
  unfold nearPrimeSeedsCheckWithFuel evenSeedGcdResidueCheck
  dsimp only
  split_ifs <;> try rfl
  cases decide (2 * Nat.gcd ((q - 1) / 4) nearNinePrimeHalfIndexProduct < 2 ^ fuel) <;> rfl

/-- The checked prime candidate divides neither seed at a prime half-index in the window. -/
theorem prime_seed_not_dvd_of_checked_candidate_with_fuel {fuel x t a : ℕ}
    (hx : x.Prime) (hxLo : 122 < x) (ht : t.Prime) (htLo : 191 ≤ t) (htHi : t ≤ 245817)
    (ha : a = 2 ∨ a = 11) (hChecked : nearPrimeSeedsCheckWithFuel fuel x = true) :
    ¬ x ∣ a ^ (2 * t) + 1 := by
  rw [near_prime_seeds_check_eq] at hChecked
  obtain ⟨hTwo, hEleven⟩ := Bool.and_eq_true_iff.mp hChecked
  have htOdd := ht.odd_of_ne_two (by omega)
  have htK := near_nine_prime_half_index_dvd_product ht htLo htHi
  rw [Nat.add_comm (a ^ (2 * t)) 1]
  rcases ha with rfl | rfl
  · exact even_seed_not_dvd_of_gcd_residue_check hx (by decide)
      ((by decide : (2 : ℕ) ^ 2 + 1 ≤ 122).trans_lt hxLo)
      odd_near_nine_prime_half_index_product htOdd htK hTwo
  · exact even_seed_not_dvd_of_gcd_residue_check hx (by decide) hxLo
      odd_near_nine_prime_half_index_product htOdd htK hEleven

theorem prime_seed_not_dvd_of_checked_candidate {x t a : ℕ}
    (hx : x.Prime) (hxLo : 122 < x) (ht : t.Prime) (htLo : 191 ≤ t) (htHi : t ≤ 245817)
    (ha : a = 2 ∨ a = 11) (hChecked : nearPrimeSeedsCheck x = true) :
    ¬ x ∣ a ^ (2 * t) + 1 :=
  prime_seed_not_dvd_of_checked_candidate_with_fuel hx hxLo ht htLo htHi ha hChecked

#print axioms prime_seed_not_dvd_of_checked_candidate_with_fuel
#print axioms prime_seed_not_dvd_of_checked_candidate

end OMA.Erdos1052Z11NearPrimeSeedsCheck
