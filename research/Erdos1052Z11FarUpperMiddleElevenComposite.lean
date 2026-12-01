import Erdos1052Z11ElevenHalfPrimesBelow15369
import Erdos1052Z11ShortDivisorOfCompositeEleven
import Erdos1052Z11CompositeSeedBlocksAt2894
import Erdos1052Z11Exclude2918
import Erdos1052Z11ElevenSeedCompositenessBelow3166
import Erdos1052Z11PrimeElevenSeedAt2998Obstruction
import Erdos1052Z11ElevenSeedCompositenessBelow3242
import Erdos1052Z11ElevenSeedCompositenessBelow3778
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarUpperMiddleElevenComposite

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_short_divisor_of_composite_eleven)
open OMA.Erdos1052Z11ElevenHalfPrimesBelow15369
  (elevenHalfPrimesBelow15369 core45_eleven_half_prime_mem_below_15369)
open OMA.Erdos1052Z11CompositeSeedBlocksAt2894 (eleven_seed_composite_at_2894)
open OMA.Erdos1052Z11ElevenSeedCompositenessBelow3166 (eleven_seed_composite_below_3166)
open OMA.Erdos1052Z11PrimeElevenSeedAt2998Obstruction (core45_eleven_seed_not_prime_at_2998)
open OMA.Erdos1052Z11ElevenSeedCompositenessBelow3242 (eleven_seed_composite_below_3242)
open OMA.Erdos1052Z11ElevenSeedCompositenessBelow3778 (eleven_seed_composite_below_3778)
open private eleven_seed_composite_at_2918 from Erdos1052Z11Exclude2918

set_option maxRecDepth 16000
set_option exponentiation.threshold 4000

/-- The surviving eleven half-indices from 1447 through 1821. -/
def farUpperMiddleElevenHalfIndices : List ℕ :=
  [1447, 1459, 1471, 1487, 1499, 1511, 1559, 1583, 1597, 1601, 1607, 1613,
    1621, 1669, 1699, 1709, 1733, 1747, 1801]

theorem far_upper_middle_eleven_catalog_eq :
    farUpperMiddleElevenHalfIndices =
      elevenHalfPrimesBelow15369.filter (fun t => decide (1447 ≤ t ∧ t ≤ 1821)) := by
  decide +kernel

theorem far_upper_middle_eleven_catalog_length : farUpperMiddleElevenHalfIndices.length = 19 := by
  decide +kernel

theorem core45_far_upper_middle_eleven_half_mem {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 2894 ≤ n.factorization 11) (heHi : n.factorization 11 ≤ 3642) :
    n.factorization 11 / 2 ∈ farUpperMiddleElevenHalfIndices := by
  have htPrime : (n.factorization 11 / 2).Prime := by
    by_contra hComposite
    have hLarge := (core45_short_divisor_of_composite_eleven h hS hm4 he4 hb hCore
      (heHi.trans_lt (by decide)) hComposite).1
    omega
  rw [far_upper_middle_eleven_catalog_eq, List.mem_filter]
  exact ⟨core45_eleven_half_prime_mem_below_15369 h hS hm4 he4 hb hCore
    (heHi.trans_lt (by decide)) htPrime, decide_eq_true ⟨by omega, by omega⟩⟩

private theorem eleven_seed_not_prime_of_catalog {n b t : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (ht : t ∈ farUpperMiddleElevenHalfIndices) (he : n.factorization 11 = 2 * t) :
    ¬ ((1 + (11 : ℕ) ^ n.factorization 11) / 122).Prime := by
  rw [he]
  simp only [farUpperMiddleElevenHalfIndices, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact eleven_seed_composite_at_2894.2
  · exact eleven_seed_composite_at_2918.2
  · exact (eleven_seed_composite_below_3166 (e := 2 * 1471) (by decide)).2
  · exact (eleven_seed_composite_below_3166 (e := 2 * 1487) (by decide)).2
  · exact core45_eleven_seed_not_prime_at_2998 h hS hm4 he4 hb hCore he
  · exact (eleven_seed_composite_below_3166 (e := 2 * 1511) (by decide)).2
  · exact (eleven_seed_composite_below_3166 (e := 2 * 1559) (by decide)).2
  · exact (eleven_seed_composite_below_3242 (e := 2 * 1583) (by decide)).2
  · exact (eleven_seed_composite_below_3242 (e := 2 * 1597) (by decide)).2
  · exact (eleven_seed_composite_below_3242 (e := 2 * 1601) (by decide)).2
  · exact (eleven_seed_composite_below_3242 (e := 2 * 1607) (by decide)).2
  · exact (eleven_seed_composite_below_3242 (e := 2 * 1613) (by decide)).2
  · exact (eleven_seed_composite_below_3778 (t := 1621) (by decide)).2
  · exact (eleven_seed_composite_below_3778 (t := 1669) (by decide)).2
  · exact (eleven_seed_composite_below_3778 (t := 1699) (by decide)).2
  · exact (eleven_seed_composite_below_3778 (t := 1709) (by decide)).2
  · exact (eleven_seed_composite_below_3778 (t := 1733) (by decide)).2
  · exact (eleven_seed_composite_below_3778 (t := 1747) (by decide)).2
  · exact (eleven_seed_composite_below_3778 (t := 1801) (by decide)).2

/-- Either core forces a composite normalized eleven seed throughout this exponent window. -/
theorem core45_far_upper_middle_eleven_seed_not_prime {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 2894 ≤ n.factorization 11) (heHi : n.factorization 11 ≤ 3642) :
    ¬ ((1 + (11 : ℕ) ^ n.factorization 11) / 122).Prime :=
  eleven_seed_not_prime_of_catalog h hS hm4 he4 hb hCore
    (core45_far_upper_middle_eleven_half_mem h hS hm4 he4 hb hCore heLo heHi) (by omega)

#print axioms far_upper_middle_eleven_catalog_eq
#print axioms far_upper_middle_eleven_catalog_length
#print axioms core45_far_upper_middle_eleven_half_mem
#print axioms core45_far_upper_middle_eleven_seed_not_prime

end OMA.Erdos1052Z11FarUpperMiddleElevenComposite
