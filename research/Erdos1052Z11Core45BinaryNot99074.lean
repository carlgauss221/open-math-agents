import Erdos1052Z11SophieMinusAt49537
import Erdos1052Z11Core45NoSmallSeedDivisor

namespace OMA.Erdos1052Z11Core45BinaryNot99074

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11SophieMinusAt49537 (small_divisor_dvd_normalized_binary_99074)

theorem core45_binary_ne_99074 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    padicValNat 2 n ≠ 99074 := by
  intro hm
  have hNoDvd := (core45_no_small_normalized_seed_divisor (d := 67370321)
    h hS hm4 he4 hb hCore (by decide) (by decide)).1
  rw [hm] at hNoDvd
  exact hNoDvd small_divisor_dvd_normalized_binary_99074

#print axioms core45_binary_ne_99074

end OMA.Erdos1052Z11Core45BinaryNot99074
