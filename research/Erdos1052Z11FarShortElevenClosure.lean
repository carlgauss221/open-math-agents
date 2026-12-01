import Erdos1052Z11FarShortElevenHeavySuccessor
import Erdos1052Z11FarTightElevenDirectResidue
import Erdos1052Z11FarJointElevenResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarShortElevenClosure

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarShortElevenExponentWindow (core45_far_short_eleven_half_index_constraints)
open OMA.Erdos1052Z11FarShortElevenHeavySuccessor (core45_far_short_eleven_heavy_successor)
open OMA.Erdos1052Z11FarTightElevenDirectResidue (far_tight_eleven_direct_supplier_impossible)
open OMA.Erdos1052Z11FarJointElevenResidues (far_joint_eleven_residue_obstruction)
open private linear_bound_of_eleven_power from Erdos1052Z11FarBinaryElevenLinearBounds

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- The sole eleven supplier in the short window would need a binary
correction smaller than every permitted residue gap. -/
theorem core45_far_eleven_half_power_bound {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → 26530 ≤ m → 2 ^ (m / 2 - 655) ≤ 1 + 11 ^ e := by
  intro P T m e hCount hm
  by_contra! hShort
  obtain ⟨y, r, hy, hrLe, hrDvd, hrWeight⟩ :=
    core45_far_short_eleven_heavy_successor h hS hm4 he4 hb hCore hAbsent hCount hm hShort
  obtain ⟨_, ht, htLo, htHi, _, _, _, hUpper⟩ :=
    core45_far_short_eleven_half_index_constraints h hS hm4 he4 hb hCore hAbsent hCount hm hShort
  obtain ⟨k, hk, hGap⟩ := far_joint_eleven_residue_obstruction ht htLo htHi hUpper
  change e % 4 = 2 at he4
  have heEq : 2 * (e / 2) = e := by omega
  rw [heEq] at hGap
  exact far_tight_eleven_direct_supplier_impossible (by omega : 1321 ≤ m / 2)
    (by positivity : 0 < 1 + 11 ^ e) hShort hy hrLe hrDvd hrWeight hk hGap

/-- With at most eighteen exteriors the stronger binary-eleven comparison
holds throughout the upper binary window in either far profile. -/
theorem core45_far_binary_eleven_linear_bound_of_26530_le {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → 26530 ≤ m → 37 * m ≤ 256 * e + 48542 := by
  intro P T m e hCount hm
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hPow := core45_far_eleven_half_power_bound h hS hm4 he4 hb hCore hAbsent hCount hm
  have hLinear := linear_bound_of_eleven_power (by omega : 0 < e) hPow
  omega

#print axioms core45_far_eleven_half_power_bound
#print axioms core45_far_binary_eleven_linear_bound_of_26530_le

end OMA.Erdos1052Z11FarShortElevenClosure
