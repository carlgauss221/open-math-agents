import Erdos1052Z11FarSixLargeSmallBinaryWeight
import Erdos1052Z11SmallSuccessorPairWeights
import Erdos1052Z11ExteriorBinaryBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11HeavySmallTail

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight (core45_small_subset_binary_weight_le)
open OMA.Erdos1052Z11SmallSuccessorPairWeights
  (binary_successor_pair_weight_le_of_dvd binary_successor_pair_weight_le_of_common_supplier)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- A high total small successor weight leaves just one small seed divisor.
The other small primes beyond the prefix have weight at least 30 and have
neither a link nor a shared small successor. -/
theorem core45_heavy_small_tail {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    let R := (S \ U) \ K
    S.card ≤ 14 → 1132 ≤ (∑ p ∈ S, w p) → U ⊆ S → U.card = 8 →
    (∑ p ∈ U, w p) ≤ 569 → Disjoint U K → K.Nonempty →
      K.card = 1 ∧ (∀ r ∈ R, 30 ≤ w r) ∧
      (∀ r ∈ R, ∀ d ∈ R, ¬ d ∣ r + 1) ∧
      (∀ x ≤ 10 ^ 45, ∀ r ∈ R, ∀ d ∈ R, r ∣ x + 1 → d ∣ x + 1 → r = d) := by
  intro P T S w X Y K R hSCard hW hUS hUCard hUW hDisj hKNonempty
  let m := padicValNat 2 n
  let e := n.factorization 11
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hKS : K ⊆ S := Finset.filter_subset _ _
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hKW : (∑ p ∈ K, w p) = K.card := by
    rw [Finset.sum_congr rfl (g := fun _ => 1) ?_]
    · simp
    intro p hp
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hSP (hKS hp))
    rcases (Finset.mem_filter.mp hp).2 with hpX | hpY
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0)
        (hpX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
    · have hpRaw : p ∣ 1 + 11 ^ e := hpY.trans (Nat.div_dvd_of_dvd h122)
      rw [Nat.add_comm 1] at hpRaw
      exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0) hpRaw
  let V := U ∪ K
  have hVS : V ⊆ S := Finset.union_subset hUS hKS
  have hVCard : V.card = 8 + K.card := by
    rw [show V = U ∪ K from rfl, Finset.card_union_of_disjoint hDisj, hUCard]
  have hVWeight : (∑ p ∈ V, w p) ≤ 569 + K.card := by
    rw [show V = U ∪ K from rfl, Finset.sum_union hDisj, hKW]
    omega
  have hREq : R = S \ V := by
    ext p
    simp only [R, V, Finset.mem_sdiff, Finset.mem_union, not_or]
    tauto
  have hRS : R ⊆ S := by rw [hREq]; exact Finset.sdiff_subset
  have hRCard : R.card + (8 + K.card) = S.card := by
    rw [hREq, ← hVCard]
    exact Finset.card_sdiff_add_card_eq_card hVS
  have hRWeight := core45_small_subset_binary_weight_le h hS hm4 he4 hb hCore hRS
  change (∑ p ∈ R, w p) ≤ 126 * R.card + 28 at hRWeight
  have hTotal := Finset.sum_sdiff (f := w) hVS
  rw [← hREq] at hTotal
  have hKCard : K.card = 1 := by
    have hPos := Finset.card_pos.mpr hKNonempty
    omega
  have hTail : 562 ≤ (∑ p ∈ R, w p) := by omega
  have hTailCard : R.card ≤ 5 := by omega
  have hSubWeight (F : Finset ℕ) (hFR : F ⊆ R) :
      562 ≤ (∑ p ∈ F, w p) + 126 * (5 - F.card) + 28 := by
    have hTailBound := core45_small_subset_binary_weight_le h hS hm4 he4 hb hCore
      ((Finset.sdiff_subset : R \ F ⊆ R).trans hRS)
    change (∑ p ∈ R \ F, w p) ≤ 126 * (R \ F).card + 28 at hTailBound
    rw [Finset.card_sdiff_of_subset hFR] at hTailBound
    have hSum := Finset.sum_sdiff (f := w) hFR
    omega
  have hTwoWeight (r d : ℕ) (hr : r ∈ R) (hd : d ∈ R) (hNe : r ≠ d) : 156 ≤ w r + w d := by
    have hPair := hSubWeight ({r,d} : Finset ℕ) (Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hd))
    simp [Finset.sum_pair hNe, hNe] at hPair
    omega
  refine ⟨hKCard, ?_, ?_, ?_⟩
  · intro r hr
    have hSingle := hSubWeight {r} (Finset.singleton_subset_iff.mpr hr)
    simp only [Finset.sum_singleton, Finset.card_singleton] at hSingle
    omega
  · intro r hr d hd hDvd
    obtain ⟨hrPrime, hrTwo⟩ := hP r (hSP (hRS hr))
    obtain ⟨hdPrime, hdTwo⟩ := hP d (hSP (hRS hd))
    have hNe : r ≠ d := by
      intro hEq
      have hBound := two_mul_le hdPrime hdTwo hrPrime hrTwo hDvd
      have hLo := hrPrime.two_le
      omega
    have hCap := (Finset.mem_filter.mp (hRS hr)).2
    have hLower := hTwoWeight r d hr hd hNe
    have hUpper := binary_successor_pair_weight_le_of_dvd hdPrime hdTwo hDvd hCap
    exact (show ¬ 156 ≤ 150 by decide) (hLower.trans hUpper)
  · intro x hxCap r hr d hd hrDvd hdDvd
    by_contra hNe
    obtain ⟨hrPrime, hrTwo⟩ := hP r (hSP (hRS hr))
    obtain ⟨hdPrime, hdTwo⟩ := hP d (hSP (hRS hd))
    have hLower := hTwoWeight r d hr hd hNe
    have hUpper := binary_successor_pair_weight_le_of_common_supplier
      hrPrime hdPrime hrTwo hdTwo hNe hrDvd hdDvd hxCap
    exact (show ¬ 156 ≤ 150 by decide) (hLower.trans hUpper)

#print axioms core45_heavy_small_tail

end OMA.Erdos1052Z11HeavySmallTail
