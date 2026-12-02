import Erdos1052Z11NineFourSuccessorCofactors
import Erdos1052Z11NineThreeNonseedTopology
import Erdos1052Z11NineThreeNonseedTreeElevenPower
import Erdos1052Z11NineThreeDirectBinaryFloor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeNonseedTreeBinaryFloor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineSingleEleven6500Cut (core45_nine_single_eleven_exp_ge_13094)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11NineThreeNonseedTopology (core45_nine_three_nonseed_topology)
open OMA.Erdos1052Z11NineFourSuccessorCofactors (core45_nine_four_successor_cofactors)
open OMA.Erdos1052Z11NineThreeDirectBinaryFloor (core45_nine_three_direct_binary_floor)
open OMA.Erdos1052Z11NineThreeNonseedTreeElevenPower (TreeShape three_nonseed_tree_eleven_power_lt)
open private three_nonseed_power_cut from Erdos1052Z11NineThreeDirectBinaryFloor

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 40000

private theorem pair_product_of_successors {r s t U V W : ℕ}
    (hr : r + 1 = U * t) (hs : s + 1 = V) (ht : t + 1 = W) :
    TreeShape.pair.rootProduct U V W = (r : ℤ) * s := by
  have hr' : (U : ℤ) * t - 1 = r := by
    have h : (r : ℤ) + 1 = (U : ℤ) * t := by exact_mod_cast hr
    omega
  have hs' : (V : ℤ) - 1 = s := by
    have h : (s : ℤ) + 1 = V := by exact_mod_cast hs
    omega
  have ht' : (W : ℤ) - 1 = t := by
    have h : (t : ℤ) + 1 = W := by exact_mod_cast ht
    omega
  rw [TreeShape.rootProduct, ht', hr', hs']

private theorem fork_product_of_successors {r s t U V W : ℕ}
    (hr : r + 1 = U * (s * t)) (hs : s + 1 = V) (ht : t + 1 = W) :
    TreeShape.fork.rootProduct U V W = r := by
  have hr' : (U : ℤ) * s * t - 1 = r := by
    have h : (r : ℤ) + 1 = (U : ℤ) * (s * t) := by exact_mod_cast hr
    rw [← mul_assoc] at h
    omega
  have hs' : (V : ℤ) - 1 = s := by
    have h : (s : ℤ) + 1 = V := by exact_mod_cast hs
    omega
  have ht' : (W : ℤ) - 1 = t := by
    have h : (t : ℤ) + 1 = W := by exact_mod_cast ht
    omega
  rw [TreeShape.rootProduct, ht', hs', hr']

private theorem chain_product_of_successors {r s t U V W : ℕ}
    (hr : r + 1 = U * s) (hs : s + 1 = V * t) (ht : t + 1 = W) :
    TreeShape.chain.rootProduct U V W = r := by
  have hr' : (U : ℤ) * s - 1 = r := by
    have h : (r : ℤ) + 1 = (U : ℤ) * s := by exact_mod_cast hr
    omega
  have hs' : (V : ℤ) * t - 1 = s := by
    have h : (s : ℤ) + 1 = (V : ℤ) * t := by exact_mod_cast hs
    omega
  have ht' : (W : ℤ) - 1 = t := by
    have h : (t : ℤ) + 1 = W := by exact_mod_cast ht
    omega
  rw [TreeShape.rootProduct, ht', hs', hr']

/-- With one large eleven factor and three nonseeds, the absence of a
binary supplier forces a binary valuation of at least 8314. -/
theorem core45_nine_three_nonseed_binary_floor_without_binary_supplier {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 3 →
      (∀ p ∈ B, ∀ q ∈ N, ¬ q ∣ p + 1) → 8314 ≤ m := by
  intro P T G m e X Y B E N hCount hNine hOne hThree hNoBinary
  let C (v : ℕ) := G.filter (fun p => p ∣ v + 1)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  have heLo : 13094 ≤ e :=
    core45_nine_single_eleven_exp_ge_13094 h hS hm4 he4 hb hCore hCount hNine hOne
  obtain ⟨r, s, t, hN, hrs, hrt, hst, hrY, hsY, htY, hYG, hShapes⟩ :=
    core45_nine_three_nonseed_topology h hS hm4 he4 hb hCore hCount hNine hOne hThree hNoBinary
  change N = {r, s, t} at hN
  rcases hShapes with hFlat | hOther
  · have hY : C Y = N := hFlat.1.trans hN.symm
    have hAll (p : ℕ) (hp : p ∈ N) : p ∣ Y + 1 :=
      (Finset.mem_filter.mp (hY.symm ▸ hp : p ∈ C Y)).2
    exact core45_nine_three_direct_binary_floor h hS hm4 he4 hb hCore
      hCount hNine hOne hThree hAll
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hrG : r ∈ G := hNG (by rw [hN]; simp)
  have hsG : s ∈ G := hNG (by rw [hN]; simp)
  have htG : t ∈ G := hNG (by rw [hN]; simp)
  obtain ⟨A, D, F, J, j, k, l, _, hD, hF, hJ, hCap, hj, hk, hl, hRaw, hr, hs, ht⟩ :=
    core45_nine_four_successor_cofactors h hS hm4 he4 hb hCore hCount hNine
      hYG hrG hsG htG hrY hsY htY hrs hrt hst
  let U := (2 : ℕ) ^ w r * 11 ^ j * D
  let V := (2 : ℕ) ^ w s * 11 ^ k * F
  let W := (2 : ℕ) ^ w t * 11 ^ l * J
  change 244 * A * (∏ p ∈ C Y, p) = 11 ^ e + 123 at hRaw
  change r + 1 = U * ∏ p ∈ C r, p at hr
  change s + 1 = V * ∏ p ∈ C s, p at hs
  change t + 1 = W * ∏ p ∈ C t, p at ht
  have hTree (shape : TreeShape) {Q : ℕ}
      (hRoot : shape.rootProduct U V W = (Q : ℤ)) (hQ : (∏ p ∈ C Y, p) = Q) :
      (11 : ℕ) ^ e < 11 ^ 3928 * 2 ^ (4 * (w r + w s + w t)) := by
    rw [hQ] at hRaw
    have hInt : (244 : ℤ) * A * (Q : ℤ) = ((11 ^ e : ℕ) : ℤ) + 123 := by
      exact_mod_cast hRaw
    rw [← hRoot] at hInt
    exact three_nonseed_tree_eleven_power_lt shape hD hF hJ hCap hj hk hl hInt
  have hBound : (11 : ℕ) ^ e < 11 ^ 3928 * 2 ^ (4 * (w r + w s + w t)) := by
    rcases hOther with ⟨hy, hR, hS', hT⟩ | ⟨hy, hR, hS', hT⟩ | ⟨hy, hR, hS', hT⟩
    · change C Y = {r, s} at hy
      change C r = {t} at hR
      change C s = ∅ at hS'
      change C t = ∅ at hT
      rw [hR, Finset.prod_singleton] at hr
      rw [hS', Finset.prod_empty, mul_one] at hs
      rw [hT, Finset.prod_empty, mul_one] at ht
      have hRoot : TreeShape.pair.rootProduct U V W = ((r * s : ℕ) : ℤ) := by
        rw [Nat.cast_mul]
        exact pair_product_of_successors hr hs ht
      exact hTree .pair hRoot (by rw [hy, Finset.prod_pair hrs])
    · change C Y = {r} at hy
      change C r = {s, t} at hR
      change C s = ∅ at hS'
      change C t = ∅ at hT
      rw [hR, Finset.prod_pair hst] at hr
      rw [hS', Finset.prod_empty, mul_one] at hs
      rw [hT, Finset.prod_empty, mul_one] at ht
      exact hTree .fork (fork_product_of_successors hr hs ht) (by rw [hy, Finset.prod_singleton])
    · change C Y = {r} at hy
      change C r = {s} at hR
      change C s = {t} at hS'
      change C t = ∅ at hT
      rw [hR, Finset.prod_singleton] at hr
      rw [hS', Finset.prod_singleton] at hs
      rw [hT, Finset.prod_empty, mul_one] at ht
      exact hTree .chain (chain_product_of_successors hr hs ht) (by rw [hy, Finset.prod_singleton])
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hSplit
  have hrOut : r ∉ ({s, t} : Finset ℕ) := by simp [hrs, hrt]
  rw [hNine, hThree, hN, Finset.sum_insert hrOut, Finset.sum_pair hst] at hSplit
  have hW : w r + w s + w t ≤ m - 385 := by omega
  by_contra! hBelow
  have hmCap : m ≤ 8310 := by omega
  have hWCap : w r + w s + w t ≤ 8310 - 385 := hW.trans (Nat.sub_le_sub_right hmCap _)
  have hUpper : (11 : ℕ) ^ 3928 * 2 ^ (4 * (w r + w s + w t)) ≤
      11 ^ 3928 * 2 ^ (4 * (8310 - 385)) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left _ hWCap))
  have hLower := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) heLo
  exact hBound.not_ge (hUpper.trans (three_nonseed_power_cut.trans hLower))

#print axioms core45_nine_three_nonseed_binary_floor_without_binary_supplier

end OMA.Erdos1052Z11NineThreeNonseedTreeBinaryFloor
