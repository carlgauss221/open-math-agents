import Erdos1052H2SmallDivisorSimpleSource
import Erdos1052H2BinaryCutoff135168
import Erdos1052H2ThreeDivisibilityIndex24576

namespace OMA.Erdos1052H2SmallValuationSources147456

open OMA.Erdos1052H2SmallDivisorSimpleSource (existsUnique_simple_source_of_not_dvd_binary)
open OMA.Erdos1052H2BinaryCutoff135168 (binary_prime_cutoff_of_three_dvd_lt_135168)
open OMA.Erdos1052H2ThreeDivisibilityIndex24576 (valuation_choices_below_147456_of_three_dvd)

/-- The binary prime cutoff extends to the larger window because the list
of possible valuations has not grown. -/
theorem binary_prime_cutoff_of_three_dvd_lt_147456 {n z q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 147456)
    (hq : q.Prime) (hd : q ∣ 2 ^ padicValNat 2 n + 1) :
    q = 5 ∨ q = 13 ∨ 10207256677 ≤ q := by
  have hcases := valuation_choices_below_147456_of_three_dvd h hZ hS h4 hm h3 hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
  have hsmall : padicValNat 2 n < 135168 := by omega
  exact binary_prime_cutoff_of_three_dvd_lt_135168 h hZ hS h4 hm h3 hsmall hq hd

/-- Outside the two binary exceptions and residue one modulo 64, every
odd prime divisor below the cutoff must have exactly one simple source. -/
theorem existsUnique_simple_source_below_binary_cutoff {n z p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 147456)
    (he : 32 ∣ n.factorization z)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z) (hpn : p ∣ n)
    (hp5 : p ≠ 5) (hp13 : p ≠ 13) (hpLt : p < 10207256677) (hp64 : p % 64 ≠ 1) :
    ∃! q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q ∣ n ∧ p ∣ q + 1 := by
  apply existsUnique_simple_source_of_not_dvd_binary h hS he hp hp2 hpz hpn hp64
  intro hd
  rcases binary_prime_cutoff_of_three_dvd_lt_147456 h hZ hS h4 hm h3 hlt hp hd with h5 | h13 | hge
  · exact hp5 h5
  · exact hp13 h13
  · omega

end OMA.Erdos1052H2SmallValuationSources147456
