import Erdos1052Z11TwoBinaryBlockCofactor
import Erdos1052Z11EarlyBinaryBlockWeights
import Erdos1052Z11SophieSourceBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoBinaryBlockSuccessorWeights

open scoped BigOperators
open OMA.Erdos1052Z11TwoBinaryBlockCofactor (two_binary_block_cofactor)
open OMA.Erdos1052Z11SophieSourceBudget (block)
open private single_factor_weight_lt from Erdos1052Z11EarlyBinaryBlockWeights

set_option exponentiation.threshold 13000
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

/-- A cofactor bound for the small binary support converts block residues
into a bound on the two large binary successors. -/
theorem two_binary_block_weights_lt {T S G : Finset ℕ} {A D p q M k : ℕ}
    (hPrime : ∀ x ∈ T, x.Prime) (hT : S ∪ G = T)
    (hALarge : (∏ x ∈ S, x) < A) (hDLarge : (∏ x ∈ S, x) < D)
    (hProd : A * D ∣ ∏ x ∈ T, x)
    (hPair : G.filter (fun x => x ∣ A * D) = {p, q}) (hpq : p ≠ q)
    (hSmall : (∏ x ∈ S.filter (fun x => x ∣ A * D), x) ≤ M)
    (hARes : 0 < A % 11 ^ k ∧ A % 11 ^ k + M < 11 ^ k)
    (hDRes : 0 < D % 11 ^ k ∧ D % 11 ^ k + M < 11 ^ k) :
    (∑ x ∈ G.filter (fun x => x ∣ A * D), padicValNat 11 (x + 1)) ≤ 2 * (k - 1) := by
  have hST : S ⊆ T := hT ▸ Finset.subset_union_left
  have hPos : 0 < ∏ x ∈ S.filter (fun x => x ∣ A * D), x :=
    Finset.prod_pos fun x hx => (hPrime x (hST (Finset.mem_filter.mp hx).1)).pos
  have hWeight {u v : ℕ} (hPair : G.filter (fun x => x ∣ A * D) = {u, v}) :
      padicValNat 11 (v + 1) < k := by
    obtain ⟨a, b, d, hOrientation, _, hBlock, hdDvd⟩ :=
      two_binary_block_cofactor hPrime hT hALarge hDLarge hProd hPair
    have hd : d ≤ M := (Nat.le_of_dvd hPos hdDvd).trans hSmall
    rcases hOrientation with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact single_factor_weight_lt hBlock hd hDRes.1 hDRes.2
    · exact single_factor_weight_lt hBlock hd hARes.1 hARes.2
  have hSwap : ({p, q} : Finset ℕ) = {q, p} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
  have hp := hWeight (hPair.trans hSwap)
  have hq := hWeight hPair
  rw [hPair, Finset.sum_pair hpq]
  omega

/-- At each of the two smaller exponents, five small factors leave
each large successor with eleven valuation at most 216. -/
theorem early_binary_block_217_residues {m : ℕ} (hm : m = 5314 ∨ m = 5318)
    (negative : Bool) :
    0 < block m negative % 11 ^ 217 ∧ block m negative % 11 ^ 217 + 10 ^ 225 < 11 ^ 217 := by
  rcases hm with rfl | rfl <;> cases negative <;> decide +kernel

#print axioms two_binary_block_weights_lt
#print axioms early_binary_block_217_residues

end OMA.Erdos1052Z11TwoBinaryBlockSuccessorWeights
