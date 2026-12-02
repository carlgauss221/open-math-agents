import Erdos1052Z11NineSingleEleven6500Cut
import Erdos1052Z11NineThreeDirectNonseedCofactors
import Erdos1052Z11NineThreeNonseedElevenPower
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeDirectBinaryFloor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineSingleEleven6500Cut (core45_nine_single_eleven_exp_ge_13094)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11NineThreeDirectNonseedCofactors (core45_nine_three_direct_nonseed_cofactors)
open OMA.Erdos1052Z11NineThreeNonseedElevenPower (three_direct_nonseeds_eleven_power_lt)
open private raw_eleven_product from Erdos1052Z11NineTwoNonseedElevenCaps

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 40000

private theorem three_nonseed_power_cut :
    (11 : ℕ) ^ 3928 * 2 ^ (4 * (8310 - 385)) ≤ 11 ^ 13094 := by
  decide +kernel

/-- Three nonseeds supplied by the lone eleven factor force a binary
valuation of at least 8314. -/
theorem core45_nine_three_direct_binary_floor {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 3 →
      (∀ x ∈ N, x ∣ Y + 1) → 8314 ≤ m := by
  intro P T G m e Y E N hCount hNine hOne hThree hAll
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have heLo : 13094 ≤ e :=
    core45_nine_single_eleven_exp_ge_13094 h hS hm4 he4 hb hCore hCount hNine hOne
  obtain ⟨r, s, t, A, D, F, J, j, k, l, hN, hrs, hrt, hst,
      hr, hs, ht, hA, hD, hF, hJ, hCap, hY, hR, hSShape, hTShape⟩ :=
    core45_nine_three_direct_nonseed_cofactors h hS hm4 he4 hb hCore hCount hNine hOne hThree hAll
  change N = {r, s, t} at hN
  have hYPair : Y + 1 = 2 * A * (r * s) * t := by rw [hY]; ring
  have hRaw : 244 * A * r * s * t = (11 : ℕ) ^ e + 123 := by
    rw [Nat.mul_assoc (244 * A) r s]
    exact raw_eleven_product he4 hYPair
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hSplit
  have hrOut : r ∉ ({s, t} : Finset ℕ) := by simp [hrs, hrt]
  rw [hNine, hThree, hN, Finset.sum_insert hrOut, Finset.sum_pair hst] at hSplit
  have hW : w r + w s + w t ≤ m - 385 := by omega
  have hBound : (11 : ℕ) ^ e <
      11 ^ 3928 * 2 ^ (4 * (w r + w s + w t)) :=
    three_direct_nonseeds_eleven_power_lt (show 1 ≤ e by omega)
      hr hs ht hA hD hF hJ hCap hRaw hR hSShape hTShape
  by_contra! hm
  have hmCap : m ≤ 8310 := by omega
  have hWCap : w r + w s + w t ≤ 8310 - 385 := hW.trans (Nat.sub_le_sub_right hmCap _)
  have hUpper : (11 : ℕ) ^ 3928 * 2 ^ (4 * (w r + w s + w t)) ≤
      11 ^ 3928 * 2 ^ (4 * (8310 - 385)) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left _ hWCap))
  have hLower : (11 : ℕ) ^ 13094 ≤ 11 ^ e :=
    Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) heLo
  exact hBound.not_ge (hUpper.trans (three_nonseed_power_cut.trans hLower))

#print axioms core45_nine_three_direct_binary_floor

end OMA.Erdos1052Z11NineThreeDirectBinaryFloor
