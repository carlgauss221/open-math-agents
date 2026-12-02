import Erdos1052Z11ElevenClusterJointWeight
import Erdos1052Z11Core45SixLargeSeedCases
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11FarElevenWeightBudget
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11SmallSuccessorProductAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThreeNonseedBudgetWithoutBinaryLink

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FarElevenWeightBudget
  (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11SmallSuccessorProductAtTwenty (core45_small_joint_weight_at_twenty)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ElevenClusterJointWeight
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

/-- With three large nonseeds and no binary supplier, all nonseeds lie
in the eleven successor cluster. Its joint bound cancels the eleven exponent. -/
theorem core45_three_nonseed_power_le_without_binary_link {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 3 →
      (∀ p ∈ B, ∀ r ∈ N, ¬ r ∣ p + 1) →
      2 ^ (m - 382) ≤ (2 ^ 14 * 10 ^ 503) * 11 ^ (80 + ∑ p ∈ B, padicValNat 11 (p + 1)) := by
  intro P T G m e B N hCount hG hN hNoBinary
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let v (p : ℕ) := padicValNat 11 (p + 1)
  let W := ∑ p ∈ S, w p
  let V := ∑ p ∈ S, v p
  let Vb := ∑ p ∈ B, v p
  let budget := 80 + Vb + V
  have hCases := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hE : E.card = 1 := by omega
  obtain ⟨y, hESet⟩ := Finset.card_eq_one.mp hE
  have hyE : y ∈ E := hESet.symm ▸ Finset.mem_singleton_self y
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hyE
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := (hP p (hGP hp)).1
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  change X.Coprime Y at hCoprime
  obtain ⟨hPartition, hBE, hBN, hEN⟩ := large_seed_support_partition hPrimeG hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPartition
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  have hyN : y ∉ N := fun hp => Finset.disjoint_left.mp hEN hyE hp
  have hSupply (p : ℕ) (hp : p ∈ N) : ∃ q ∈ insert y N, p ∣ q + 1 := by
    obtain ⟨q, hqG, _, hqDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hp
    change q ∈ G at hqG
    rw [hPartition, Finset.mem_union, Finset.mem_union] at hqG
    rcases hqG with (hqB | hqE) | hqN
    · exact (hNoBinary q hqB p hp hqDvd).elim
    · have heq := Finset.mem_singleton.mp (hESet ▸ hqE)
      exact ⟨q, Finset.mem_insert.mpr (Or.inl heq), hqDvd⟩
    · exact ⟨q, Finset.mem_insert_of_mem hqN, hqDvd⟩
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hySeed : 122 * y ∣ 1 + 11 ^ e :=
    (Nat.mul_dvd_mul_left 122 hyY).trans (Nat.mul_div_cancel' h122 ▸ dvd_refl _)
  have hSG : Disjoint S G := Finset.disjoint_left.mpr fun _ hpS hpG =>
    (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp hpS).2
  have hST : S ∪ G = T := by
    ext p
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hCoreV : (∑ p ∈ C, v p) ≤ 80 := core45_eleven_successor_weight_le hb
  have hTotal : e = (∑ p ∈ T, v p) + ∑ p ∈ C, v p :=
    (core45_eleven_weight_eq hP hBalance hm4 he4).trans (Finset.sum_sdiff hCoreP).symm
  rw [← hST, Finset.sum_union hSG, hPartition, Finset.sum_union hBEN,
    Finset.sum_union hBE] at hTotal
  change e = V + (Vb + (∑ p ∈ E, v p) + (∑ p ∈ N, v p)) + ∑ p ∈ C, v p at hTotal
  rw [hESet, Finset.sum_singleton] at hTotal
  have hBudget : e ≤ budget + ∑ p ∈ insert y N, v p := by
    rw [Finset.sum_insert hyN, hTotal]
    change V + (Vb + v y + (∑ p ∈ N, v p)) + (∑ p ∈ C, v p) ≤
      80 + Vb + V + (v y + ∑ p ∈ N, v p)
    calc
      _ = ((∑ p ∈ C, v p) + Vb + V) + (v y + ∑ p ∈ N, v p) := by ac_rfl
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hCoreV _) _) _
  have hPrimeN (p : ℕ) (hp : p ∈ N) : p.Prime ∧ p ≠ 2 ∧ p ≠ 11 :=
    ⟨hPrimeG p (hNG hp), by have hBig := hBig p (hNG hp); omega,
      by have hBig := hBig p (hNG hp); omega⟩
  have hPower : (2 : ℕ) ^ (∑ p ∈ N, w p) ≤ 11 ^ budget := by
    exact eleven_cluster_binary_power_le (C := N) (z := y) (e := e) (B := budget)
      hPrimeN hyN hSupply hN.le (hPrimeG y hyG).pos hySeed hBudget
  have hSmall : 2 ^ W * 11 ^ V ≤ 2 ^ 14 * 10 ^ 503 :=
    core45_small_joint_weight_at_twenty h hS hm4 he4 hb hCore hCount hG
  have hM := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hM
  rw [hG, hN] at hM
  have hmEq : m - 382 = W + ∑ p ∈ N, w p := by omega
  change (2 : ℕ) ^ (m - 382) ≤ (2 ^ 14 * 10 ^ 503) * 11 ^ (80 + Vb)
  calc
    _ = 2 ^ W * 2 ^ (∑ p ∈ N, w p) := by rw [hmEq, pow_add]
    _ ≤ 2 ^ W * 11 ^ budget := Nat.mul_le_mul_left _ hPower
    _ = (2 ^ W * 11 ^ V) * 11 ^ (80 + Vb) := by
      have hOrder : budget = V + (80 + Vb) := Nat.add_comm _ _
      rw [hOrder, pow_add (11 : ℕ) V (80 + Vb), ← Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ hSmall

#print axioms core45_three_nonseed_power_le_without_binary_link

end OMA.Erdos1052Z11ThreeNonseedBudgetWithoutBinaryLink
