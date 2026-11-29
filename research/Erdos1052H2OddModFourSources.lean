import Erdos1052H2SmallDivisorSimpleSource
import Erdos1052H2BinarySupplierPrimeIndex

namespace OMA.Erdos1052H2OddModFourSources

open OMA.Erdos1052H2SmallDivisorSimpleSource (existsUnique_simple_source_of_not_dvd_binary)
open OMA.Erdos1052H2BinarySupplierPrimeIndex (four_dvd_predecessor_of_even_binary_supplier)

/-- A prime congruent to three modulo four cannot be supplied by the
binary term when the valuation is two modulo four. -/
theorem not_dvd_binary_of_three_mod_four {m p : ℕ}
    (hm : m % 4 = 2) (hp : p.Prime) (hp4 : p % 4 = 3) :
    ¬ p ∣ 2 ^ m + 1 := by
  intro hd
  have hEven : m = 2 * (m / 2) := by omega
  have hd' : p ∣ 2 ^ (2 * (m / 2)) + 1 := by simpa only [← hEven] using hd
  have hpPeriod := four_dvd_predecessor_of_even_binary_supplier (by omega) hp hd'
  have := hp.two_le
  omega

/-- Under the repeated-prime exponent constraint, every simple divisor
congruent to three modulo four has a unique simple source. -/
theorem existsUnique_simple_source_of_three_mod_four {n z p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = z)
    (he : 32 ∣ n.factorization z) (hm4 : padicValNat 2 n % 4 = 2)
    (hp : p.Prime) (hpz : p ≠ z) (hpn : p ∣ n) (hp4 : p % 4 = 3) :
    ∃! q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q ∣ n ∧ p ∣ q + 1 :=
  existsUnique_simple_source_of_not_dvd_binary h hS he hp (by omega) hpz hpn
    (by omega) (not_dvd_binary_of_three_mod_four hm4 hp hp4)

end OMA.Erdos1052H2OddModFourSources
