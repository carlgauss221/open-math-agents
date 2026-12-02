import Erdos1052Z11NineThreeBinaryUpperCatalog
import Erdos1052Z11NineThreeBinaryMiddleFermatData

namespace OMA.Erdos1052Z11NineThreeBinaryHigherCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineThreeBinaryUpperCatalog (core45_nine_three_binary_half_in_upper_catalog)
open OMA.Erdos1052Z11NineThreeBinarySophieSign
  (core45_nine_three_binary_sophie_prime_sign sophie_block_not_prime_of_checked_successor)
open OMA.Erdos1052Z11NineThreeBinaryMiddleFermatRows
  (higherThreeBinaryIndices middle_fermat_witness_of_index)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

/-- With exactly three large binary factors, the next 64 Fermat certificates
leave the 160-element catalog at half-indices at least 50833. -/
theorem core45_nine_three_binary_half_in_higher_catalog {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let s := m / 2
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 20 → G.card = 9 → B.card = 3 →
      s ∈ higherThreeBinaryIndices ∧ 101666 ≤ m := by
  intro P T G m s B hCount hNine hThree
  obtain ⟨hUpper,_⟩ := core45_nine_three_binary_half_in_upper_catalog
    h hS hm4 he4 hb hCore hCount hNine hThree
  have hAbove : 50833 ≤ s := by
    by_contra! hBelow
    obtain ⟨sign,r,hSuccessor,hComposite⟩ := middle_fermat_witness_of_index hUpper hBelow
    obtain ⟨hDivides,hPrime⟩ := core45_nine_three_binary_sophie_prime_sign
      h hS hm4 he4 hb hCore hCount hNine hThree
    have hOther := sophie_block_not_prime_of_checked_successor
      h hS hm4 he4 hb hCore (hDivides (!sign)) hSuccessor
    cases sign
    · exact hPrime.elim hComposite hOther
    · exact hPrime.elim hOther hComposite
  have hOld := (Finset.mem_filter.mp hUpper).1
  exact ⟨Finset.mem_filter.mpr ⟨hOld,hAbove⟩,by change 50833 ≤ m / 2 at hAbove; omega⟩

#print axioms core45_nine_three_binary_half_in_higher_catalog

end OMA.Erdos1052Z11NineThreeBinaryHigherCatalog
