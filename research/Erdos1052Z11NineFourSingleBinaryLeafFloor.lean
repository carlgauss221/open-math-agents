import Erdos1052Z11NineFourSingleBinaryLeafTopology
import Erdos1052Z11NineFourSuccessorCofactors
import Erdos1052Z11NineThreeNonseedTreeBinaryFloor
import Erdos1052Z11NineThreeNonseedTreeElevenPower
import Erdos1052Z11NineThreeNonseedElevenPower
import Erdos1052Z11NineSingleEleven6500Cut
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourSingleBinaryLeafFloor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineFourSingleBinaryLeafTopology (core45_nine_four_single_binary_leaf_topology)
open OMA.Erdos1052Z11NineFourSuccessorCofactors (core45_nine_four_successor_cofactors)
open OMA.Erdos1052Z11NineSingleEleven6500Cut (core45_nine_single_eleven_exp_ge_13094)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11NineThreeNonseedTreeElevenPower (TreeShape three_nonseed_tree_eleven_power_lt)
open OMA.Erdos1052Z11NineThreeNonseedElevenPower (three_direct_nonseeds_eleven_power_lt)
open private pair_product_of_successors fork_product_of_successors chain_product_of_successors
  from Erdos1052Z11NineThreeNonseedTreeBinaryFloor

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 40000

private theorem four_nonseed_single_binary_leaf_power_cut :
    (11 : ℕ) ^ 3928 * 2 ^ (4 * (8310 - 384)) ≤ 11 ^ 13094 := by
  decide +kernel

/-- The three nonseeds descending from the eleven factor force a binary exponent of at least 8314. -/
theorem core45_nine_four_single_binary_leaf_floor {n b p t : ℕ}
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
    let B := G.filter (fun x => x ∣ X)
    let E := G.filter (fun x => x ∣ Y)
    let N := G.filter (fun x => ¬ x ∣ 2 ^ m + 1 ∧ ¬ x ∣ 1 + 11 ^ e)
    let C (x : ℕ) := G.filter (fun q => q ∣ x + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 4 →
      p ∈ B → t ∈ N → C p = {t} → C t = ∅ →
      (∀ x ∈ B, x ≠ p → C x = ∅) → 8314 ≤ m := by
  intro P T G m e X Y B E N C hCount hNine hOne hFour hp htN hCp hCt hOther
  let S := T.filter (fun q => q ≤ 10 ^ 45)
  let M := N.erase t
  let w (q : ℕ) := padicValNat 2 (q + 1)
  change m % 4 = 2 at hm4
  have heLo : 13094 ≤ e := core45_nine_single_eleven_exp_ge_13094
    h hS hm4 he4 hb hCore hCount hNine hOne
  obtain ⟨r, s, v, hM, hrs, hrv, hsv, hrY, hsY, hvY, hYG, hShapes⟩ :=
    core45_nine_four_single_binary_leaf_topology
      h hS hm4 he4 hb hCore hCount hNine hOne hFour hp htN hCp hCt hOther
  change M = {r, s, v} at hM
  have hMN : M ⊆ N := fun _ hq => Finset.mem_of_mem_erase hq
  have hMG : M ⊆ G := hMN.trans (Finset.filter_subset _ _)
  have hrG : r ∈ G := hMG (by rw [hM]; simp)
  have hsG : s ∈ G := hMG (by rw [hM]; simp)
  have hvG : v ∈ G := hMG (by rw [hM]; simp)
  have hPositive {q : ℕ} (hq : q ∈ G) : 0 < q :=
    (Nat.zero_le (10 ^ 45)).trans_lt (Finset.mem_filter.mp hq).2
  have hrOut : r ∉ ({s, v} : Finset ℕ) := by simp [hrs, hrv]
  obtain ⟨A, D, F, J, j, k, l, hA, hD, hF, hJ, hCap, hj, hk, hl, hRaw, hr, hs, hv⟩ :=
    core45_nine_four_successor_cofactors h hS hm4 he4 hb hCore hCount hNine
      hYG hrG hsG hvG hrY hsY hvY hrs hrv hsv
  let U := (2 : ℕ) ^ w r * 11 ^ j * D
  let V := (2 : ℕ) ^ w s * 11 ^ k * F
  let W := (2 : ℕ) ^ w v * 11 ^ l * J
  change 244 * A * (∏ q ∈ C Y, q) = 11 ^ e + 123 at hRaw
  change r + 1 = U * ∏ q ∈ C r, q at hr
  change s + 1 = V * ∏ q ∈ C s, q at hs
  change v + 1 = W * ∏ q ∈ C v, q at hv
  have hTree (shape : TreeShape) {Q : ℕ}
      (hRoot : shape.rootProduct U V W = (Q : ℤ)) (hQ : (∏ q ∈ C Y, q) = Q) :
      (11 : ℕ) ^ e < 11 ^ 3928 * 2 ^ (4 * (w r + w s + w v)) := by
    rw [hQ] at hRaw
    have hInt : (244 : ℤ) * A * (Q : ℤ) = ((11 ^ e : ℕ) : ℤ) + 123 := by
      exact_mod_cast hRaw
    rw [← hRoot] at hInt
    exact three_nonseed_tree_eleven_power_lt shape hD hF hJ hCap hj hk hl hInt
  have hBound : (11 : ℕ) ^ e < 11 ^ 3928 * 2 ^ (4 * (w r + w s + w v)) := by
    rcases hShapes with ⟨hY, hR, hS', hV⟩ | ⟨hY, hR, hS', hV⟩ |
      ⟨hY, hR, hS', hV⟩ | ⟨hY, hR, hS', hV⟩
    · change C Y = {r, s, v} at hY
      change C r = ∅ at hR
      change C s = ∅ at hS'
      change C v = ∅ at hV
      rw [hY, Finset.prod_insert hrOut, Finset.prod_pair hsv] at hRaw
      have hFlatRaw : 244 * A * r * s * v = (11 : ℕ) ^ e + 123 := by
        simpa only [Nat.mul_assoc] using hRaw
      rw [hR, Finset.prod_empty, mul_one] at hr
      rw [hS', Finset.prod_empty, mul_one] at hs
      rw [hV, Finset.prod_empty, mul_one] at hv
      exact three_direct_nonseeds_eleven_power_lt (a := w r) (b := w s) (c := w v)
        (j := j) (k := k) (l := l) (show 1 ≤ e by omega)
        (hPositive hrG) (hPositive hsG) (hPositive hvG) hA hD hF hJ hCap hFlatRaw hr hs hv
    · change C Y = {r, s} at hY
      change C r = {v} at hR
      change C s = ∅ at hS'
      change C v = ∅ at hV
      rw [hR, Finset.prod_singleton] at hr
      rw [hS', Finset.prod_empty, mul_one] at hs
      rw [hV, Finset.prod_empty, mul_one] at hv
      have hRoot : TreeShape.pair.rootProduct U V W = ((r * s : ℕ) : ℤ) := by
        rw [Nat.cast_mul]
        exact pair_product_of_successors hr hs hv
      exact hTree .pair hRoot (by rw [hY, Finset.prod_pair hrs])
    · change C Y = {r} at hY
      change C r = {s, v} at hR
      change C s = ∅ at hS'
      change C v = ∅ at hV
      rw [hR, Finset.prod_pair hsv] at hr
      rw [hS', Finset.prod_empty, mul_one] at hs
      rw [hV, Finset.prod_empty, mul_one] at hv
      exact hTree .fork (fork_product_of_successors hr hs hv) (by rw [hY, Finset.prod_singleton])
    · change C Y = {r} at hY
      change C r = {s} at hR
      change C s = {v} at hS'
      change C v = ∅ at hV
      rw [hR, Finset.prod_singleton] at hr
      rw [hS', Finset.prod_singleton] at hs
      rw [hV, Finset.prod_empty, mul_one] at hv
      exact hTree .chain (chain_product_of_successors hr hs hv) (by rw [hY, Finset.prod_singleton])
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ q ∈ S, w q) + (G.card - N.card) + (∑ q ∈ N, w q) + 379 at hSplit
  rw [hNine, hFour] at hSplit
  have hSum : (∑ q ∈ M, w q) ≤ ∑ q ∈ N, w q :=
    Finset.sum_le_sum_of_subset_of_nonneg hMN (fun _ _ _ => Nat.zero_le _)
  rw [hM, Finset.sum_insert hrOut, Finset.sum_pair hsv] at hSum
  have hW : w r + w s + w v ≤ m - 384 := by omega
  by_contra! hBelow
  have hmCap : m ≤ 8310 := by omega
  have hWCap : w r + w s + w v ≤ 8310 - 384 := hW.trans (Nat.sub_le_sub_right hmCap _)
  have hUpper : (11 : ℕ) ^ 3928 * 2 ^ (4 * (w r + w s + w v)) ≤
      11 ^ 3928 * 2 ^ (4 * (8310 - 384)) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left _ hWCap))
  have hLower : (11 : ℕ) ^ 13094 ≤ 11 ^ e := Nat.pow_le_pow_right (by decide) heLo
  exact hBound.not_ge (hUpper.trans (four_nonseed_single_binary_leaf_power_cut.trans hLower))

#print axioms core45_nine_four_single_binary_leaf_floor

end OMA.Erdos1052Z11NineFourSingleBinaryLeafFloor
