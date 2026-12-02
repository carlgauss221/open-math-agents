import Erdos1052Z11NineTwoNonseedLargeElevenResidues
import Erdos1052Z11NineTwoNonseedLargeElevenArithmetic
import Erdos1052Z11NineTwoNonseedValuationOrders
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoNonseedLargeElevenWeight

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NineTwoNonseedDirectCofactors (core45_nine_two_nonseed_direct_cofactors)
open OMA.Erdos1052Z11NineTwoNonseedElevenCaps (core45_nine_two_nonseeds_eleven_caps)
open OMA.Erdos1052Z11NineSingleElevenFermatCut (core45_nine_single_eleven_exp_ge_10002)
open OMA.Erdos1052Z11NineTwoNonseedValuationOrders (core45_nine_two_nonseeds_opposite_valuation_orders)
open OMA.Erdos1052Z11NineTwoNonseedLargeElevenResidues
open OMA.Erdos1052Z11NineTwoNonseedLargeElevenArithmetic (larger_eleven_weight_gt_of_binary_partner)
open private raw_eleven_product from Erdos1052Z11NineTwoNonseedElevenCaps

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 12000

/-- The nonseed with the smaller binary successor weight carries a
large eleven power in its successor. -/
theorem core45_nine_two_nonseeds_large_eleven_weight {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 2 →
      ∃ r s, N = {r, s} ∧ padicValNat 2 (r + 1) < padicValNat 2 (s + 1) ∧
        2231 ≤ padicValNat 11 (r + 1) ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) → 2293 ≤ padicValNat 11 (r + 1)) := by
  intro P T G m e Y E N hCount hNine hOne hTwo
  change e % 4 = 2 at he4
  have heLo : 10002 ≤ e :=
    core45_nine_single_eleven_exp_ge_10002 h hS hm4 he4 hb hCore hCount hNine hOne
  obtain ⟨_, heHi, heFar⟩ :=
    core45_nine_two_nonseeds_eleven_caps h hS hm4 he4 hb hCore hCount hNine hOne hTwo
  change e ≤ 125266 at heHi
  change (∀ c ∈ closePrimes, ¬ c ∣ n) → e ≤ 120102 at heFar
  have heEven : 2 * (e / 2) = e := by omega
  have htLo : 5001 ≤ e / 2 := by omega
  have htHi : e / 2 ≤ 62633 := by omega
  obtain ⟨hmLo, hmFar, r, s, hPair, hTwoOrder, _, hrSmall, _, hsBudget⟩ :=
    core45_nine_two_nonseeds_opposite_valuation_orders h hS hm4 he4 hb hCore hCount hNine hOne hTwo
  have hrs : r ≠ s := by
    intro hEq
    subst s
    exact lt_irrefl _ hTwoOrder
  obtain ⟨A, D, F, j, k, _, _, hF, hCap, hCapFar, hYShape, hR, _⟩ :=
    core45_nine_two_nonseed_direct_cofactors h hS hm4 he4 hb hCore hCount hNine hOne hPair hrs
  have hAD : A * D ≤ A * D * F := Nat.le_mul_of_pos_right _ hF
  have hRaw := raw_eleven_product he4 hYShape
  have hCommonResidue := two_nonseed_large_eleven_common_residue htLo htHi
  rw [heEven] at hCommonResidue
  have hsLarge : 11140 ≤ padicValNat 2 (s + 1) := (Nat.sub_le_sub_right hmLo 3158).trans hsBudget
  have hrLarge : 2231 ≤ padicValNat 11 (r + 1) :=
    (larger_eleven_weight_gt_of_binary_partner (C := 10 ^ 508) (low := 11140)
      (cut := 2230) (hAD.trans hCap) hrSmall hsLarge hR hRaw hCommonResidue)
  refine ⟨r, s, hPair, hTwoOrder, hrLarge, ?_⟩
  intro hAbsent
  have htFar : e / 2 ≤ 60051 := Nat.div_le_div_right (heFar hAbsent)
  have hFarResidue := two_nonseed_large_eleven_far_residue htLo htFar
  rw [heEven] at hFarResidue
  have hsFar : 11284 ≤ padicValNat 2 (s + 1) :=
    (Nat.sub_le_sub_right (hmFar hAbsent) 3158).trans hsBudget
  exact (larger_eleven_weight_gt_of_binary_partner (C := 10 ^ 487) (low := 11284)
    (cut := 2292) (hAD.trans (hCapFar hAbsent)) hrSmall hsFar hR hRaw hFarResidue)

#print axioms core45_nine_two_nonseeds_large_eleven_weight

end OMA.Erdos1052Z11NineTwoNonseedLargeElevenWeight
