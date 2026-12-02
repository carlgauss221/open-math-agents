import Erdos1052Z11ElevenClusterJointWeight
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11SmallSuccessorProductAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11OneBinarySupplierBudgetAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FarElevenWeightBudget
  (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11SmallSuccessorProductAtTwenty (core45_small_joint_weight_at_twenty)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ElevenClusterJointWeight
  (eleven_cluster_binary_power_le successor_cluster_joint_weight_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

private theorem eleven_budget_of_split {e vS vB vC vK vY vCore : ℕ}
    (hTotal : e = vS + (vB + vY + (vC + vK)) + vCore) (hCore : vCore ≤ 80) :
    e ≤ (vS + (80 + (vB + vC))) + (vY + vK) := by
  omega

private theorem combine_weight_bounds {wS wC wK vS vB vC : ℕ}
    (hSmall : (2 : ℕ) ^ wS * 11 ^ vS ≤ 2 ^ 14 * 10 ^ 503)
    (hEleven : (2 : ℕ) ^ wK ≤ 11 ^ (vS + (80 + (vB + vC)))) :
    (2 : ℕ) ^ (wS + (wC + wK)) ≤
      (2 ^ 14 * 10 ^ 503) * 11 ^ 80 * (2 ^ wC * 11 ^ (vB + vC)) := calc
  _ = (2 ^ wS * 2 ^ wK) * 2 ^ wC := by
    rw [pow_add (2 : ℕ) wS, pow_add (2 : ℕ) wC]
    ac_rfl
  _ ≤ (2 ^ wS * 11 ^ (vS + (80 + (vB + vC)))) * 2 ^ wC :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hEleven)
  _ = (2 ^ wS * 11 ^ vS) * 11 ^ 80 * (2 ^ wC * 11 ^ (vB + vC)) := by
    rw [pow_add (11 : ℕ) vS, pow_add (11 : ℕ) 80]
    ac_rfl
  _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hSmall)

/-- In the six-large profile, a binary cluster and an eleven cluster partition
the three large nonseeds. Cancelling the eleven cluster leaves a joint bound
on the binary cluster and both binary factors. -/
theorem core45_three_nonseed_power_le_with_one_binary_supplier {n b p q y : ℕ}
    {C K : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let v (p : ℕ) := padicValNat 11 (p + 1)
    let Wc := ∑ r ∈ C, w r
    let Vc := ∑ r ∈ C, v r
    let Vb := ∑ r ∈ B, v r
    T.card ≤ 20 → G.card = 6 → N.card = 3 →
      p ≠ q → B = {p, q} → E = {y} →
      Disjoint C K → C ∪ K = N → C.card ≤ 2 → K.card ≤ 2 →
      (∀ r ∈ C, ∃ u ∈ insert p C, r ∣ u + 1) →
      (∀ r ∈ K, ∃ u ∈ insert y K, r ∣ u + 1) →
      (2 ^ (m - 382) ≤ (2 ^ 14 * 10 ^ 503) * 11 ^ 80 * (2 ^ Wc * 11 ^ (Vb + Vc))) ∧
        (2 ^ Wc * 11 ^ (Vc + v p) ≤ 4 * (p + 1)) := by
  intro P T G m e B E N w v Wc Vc Vb hCount hG hN _ hPair hESet hDis hUnion hC hK hCS hKS
  let F := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let Ws := ∑ p ∈ S, w p
  let Vs := ∑ p ∈ S, v p
  let Wk := ∑ p ∈ K, w p
  let Vk := ∑ p ∈ K, v p
  let budget := Vs + (80 + (Vb + Vc))
  have hpB : p ∈ B := hPair.symm ▸ Finset.mem_insert_self _ _
  have hyE : y ∈ E := hESet.symm ▸ Finset.mem_singleton_self y
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hyE
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimeG (r : ℕ) (hr : r ∈ G) : r.Prime := (hP r (hGP hr)).1
  have hBig (r : ℕ) (hr : r ∈ G) : 122 < r :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hr).2
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  change X.Coprime Y at hCoprime
  obtain ⟨hPartition, hBE, hBN, hEN⟩ := large_seed_support_partition hPrimeG hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPartition
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  have hCN : C ⊆ N := hUnion ▸ Finset.subset_union_left
  have hKN : K ⊆ N := hUnion ▸ Finset.subset_union_right
  have hpC : p ∉ C := fun hr => Finset.disjoint_left.mp hBN hpB (hCN hr)
  have hyK : y ∉ K := fun hr => Finset.disjoint_left.mp hEN hyE (hKN hr)
  have hPrimeN (r : ℕ) (hr : r ∈ N) : r.Prime ∧ r ≠ 2 ∧ r ≠ 11 :=
    ⟨hPrimeG r (hNG hr), by have hLarge := hBig r (hNG hr); omega,
      by have hLarge := hBig r (hNG hr); omega⟩
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hySeed : 122 * y ∣ 1 + 11 ^ e := by
    have hyScaled : 122 * y ∣ 122 * ((1 + 11 ^ e) / 122) :=
      Nat.mul_dvd_mul_left 122 hyY
    rwa [Nat.mul_div_cancel' h122] at hyScaled
  have hSG : Disjoint S G := Finset.disjoint_left.mpr fun _ hpS hpG =>
    (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp hpS).2
  have hST : S ∪ G = T := by
    ext r
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hCoreV : (∑ r ∈ F, v r) ≤ 80 := core45_eleven_successor_weight_le hb
  have hTotal : e = (∑ r ∈ T, v r) + ∑ r ∈ F, v r :=
    (core45_eleven_weight_eq hP hBalance hm4 he4).trans (Finset.sum_sdiff hCoreP).symm
  rw [← hST, Finset.sum_union hSG, hPartition, Finset.sum_union hBEN,
    Finset.sum_union hBE] at hTotal
  change e = Vs + (Vb + (∑ r ∈ E, v r) + (∑ r ∈ N, v r)) + ∑ r ∈ F, v r at hTotal
  rw [hESet, Finset.sum_singleton, ← hUnion, Finset.sum_union hDis] at hTotal
  have hBudget : e ≤ budget + ∑ r ∈ insert y K, v r := by
    rw [Finset.sum_insert hyK]
    exact eleven_budget_of_split hTotal hCoreV
  have hPower : (2 : ℕ) ^ Wk ≤ 11 ^ budget :=
    eleven_cluster_binary_power_le (C := K) (z := y) (e := e) (B := budget)
      (fun r hr => hPrimeN r (hKN hr)) hyK hKS (hK.trans (by decide))
      (hPrimeG y hyG).pos hySeed hBudget
  have hSmall : (2 : ℕ) ^ Ws * 11 ^ Vs ≤ 2 ^ 14 * 10 ^ 503 :=
    core45_small_joint_weight_at_twenty h hS hm4 he4 hb hCore hCount hG
  have hM := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = Ws + (G.card - N.card) + (∑ r ∈ N, w r) + 379 at hM
  rw [hG, hN, ← hUnion, Finset.sum_union hDis] at hM
  change m = Ws + (6 - 3) + (Wc + Wk) + 379 at hM
  have hmEq : m - 382 = Ws + (Wc + Wk) := by omega
  refine ⟨?_, ?_⟩
  · rw [hmEq]
    exact combine_weight_bounds hSmall hPower
  · have hJoint := successor_cluster_joint_weight_le (C := C) (z := p)
      (fun r hr => hPrimeN r (hCN hr)) hpC hCS
    rw [Finset.sum_insert hpC] at hJoint
    change (2 : ℕ) ^ Wc * 11 ^ (v p + Vc) ≤ 2 ^ C.card * (p + 1) at hJoint
    calc
      _ = (2 : ℕ) ^ Wc * 11 ^ (v p + Vc) := by rw [Nat.add_comm Vc (v p)]
      _ ≤ 2 ^ C.card * (p + 1) := hJoint
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hC)

#print axioms core45_three_nonseed_power_le_with_one_binary_supplier

end OMA.Erdos1052Z11OneBinarySupplierBudgetAtTwenty
