import Erdos1052Z11FarShortElevenExponentWindow
import Erdos1052Z11FarJointHalfIndexCatalog

namespace OMA.Erdos1052Z11FarJointHalfIndices

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarShortElevenExponentWindow (core45_far_short_eleven_half_index_constraints)
open OMA.Erdos1052Z11FarJointHalfIndexCatalog
  (farJointHalfIndexPairs far_joint_half_index_pair_mem far_joint_half_index_pair_bounds)

set_option maxRecDepth 16000

/-- The two half-indices lie in the checked joint catalog when the eleven seed
is smaller than the bound forced by at most two large nonseeds. -/
theorem core45_far_short_eleven_half_index_pair_mem {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → 26530 ≤ m → 1 + 11 ^ e < 2 ^ (m / 2 - 655) →
      (m / 2, e / 2) ∈ farJointHalfIndexPairs := by
  intro P T m e hCount hm hShort
  obtain ⟨hs, ht, htLo, htHi, hLinearLo, hLinearHi, hPow⟩ :=
    core45_far_short_eleven_half_index_constraints h hS hm4 he4 hb hCore hAbsent hCount hm hShort
  exact far_joint_half_index_pair_mem hs ht htLo htHi hLinearLo hLinearHi hPow

/-- The smallest binary and largest eleven half-index in the joint catalog
give bounds on the actual two valuations. -/
theorem core45_far_short_eleven_valuation_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → 26530 ≤ m → 1 + 11 ^ e < 2 ^ (m / 2 - 655) →
      27238 ≤ m ∧ e ≤ 6782 := by
  intro P T m e hCount hm hShort
  have hmem :=
    core45_far_short_eleven_half_index_pair_mem h hS hm4 he4 hb hCore hAbsent hCount hm hShort
  obtain ⟨hs, ht⟩ := far_joint_half_index_pair_bounds hmem
  change e % 4 = 2 at he4
  omega

#print axioms core45_far_short_eleven_half_index_pair_mem
#print axioms core45_far_short_eleven_valuation_bounds

end OMA.Erdos1052Z11FarJointHalfIndices
