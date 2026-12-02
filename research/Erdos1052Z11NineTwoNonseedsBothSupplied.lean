import Erdos1052Z11NineTwoNonseedsSupplierChain
import Erdos1052Z11NineSingleElevenChainCofactors
import Erdos1052Z11NineSingleElevenChainArithmetic

namespace OMA.Erdos1052Z11NineTwoNonseedsBothSupplied

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineSingleElevenSuppliers
  (core45_nine_single_eleven_prime_and_index_bounds core45_nine_single_eleven_suppliers)
open OMA.Erdos1052Z11NineTwoNonseedsSupplierChain (core45_nine_two_nonseeds_chain_of_single_supplier)
open OMA.Erdos1052Z11NineSingleElevenChainCofactors (core45_nine_single_eleven_chain_cofactors)
open OMA.Erdos1052Z11NineSingleElevenChainArithmetic (single_eleven_chain_weight_sum_le_3712)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 2400

/-- If exactly two large exterior primes belong to neither normalized seed,
both must divide the successor of the unique large eleven factor. -/
theorem core45_nine_two_nonseeds_both_supplied_by_single_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let R := N.filter (fun p => p ∣ Y + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 2 → R = N := by
  intro P T G m e Y E N R hCount hNine hOne hTwo
  have hNonempty : R.Nonempty :=
    (core45_nine_single_eleven_suppliers h hS hm4 he4 hb hCore hCount hNine hOne).1
  have hSubset : R ⊆ N := Finset.filter_subset _ _
  have hLo := Finset.card_pos.mpr hNonempty
  have hHi := Finset.card_le_card hSubset
  have hNotOne : R.card ≠ 1 := by
    intro hSingle
    obtain ⟨r, s, hPair, hrs, hr, hs, hsDvd, hWeight, hmLo, hmBudget⟩ :=
      core45_nine_two_nonseeds_chain_of_single_supplier h hS hm4 he4 hb hCore
        hCount hNine hOne hTwo hSingle
    obtain ⟨A, D, j, hA, hAD, hShape, hChain⟩ :=
      core45_nine_single_eleven_chain_cofactors h hS hm4 he4 hb hCore
        hCount hNine hOne hPair hrs hr hs hsDvd
    obtain ⟨_, heHalfLo, heHalfHi⟩ :=
      core45_nine_single_eleven_prime_and_index_bounds h hS hm4 he4 hb hCore hCount hNine hOne
    change 246 ≤ e / 2 at heHalfLo
    change e / 2 ≤ 124933 at heHalfHi
    change e % 4 = 2 at he4
    have hSum := single_eleven_chain_weight_sum_le_3712 he4 (by omega) heHalfHi
      hA hAD hShape hChain hWeight
    exact (by decide : ¬ (5314 : ℕ) ≤ 1446 + 3712)
      (hmLo.trans (hmBudget.trans (Nat.add_le_add_left hSum 1446)))
  exact Finset.eq_of_subset_of_card_le hSubset (by omega)

#print axioms core45_nine_two_nonseeds_both_supplied_by_single_eleven

end OMA.Erdos1052Z11NineTwoNonseedsBothSupplied
