import Erdos1052Z11SmallExteriorWeightAtThree
import Erdos1052Z11SmallSuccessorWeight141
import Erdos1052Z11BinaryHalfModEight

namespace OMA.Erdos1052Z11FourSmallExteriorWeightCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight (core45_small_subset_binary_weight_le)
open OMA.Erdos1052Z11SmallExteriorWeightAtThree (core45_small_subset_binary_weight_le_of_card_le_three)
open OMA.Erdos1052Z11SmallSuccessorWeight141 (small_successor_weight_le_141)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)

/-- The weight of four small exteriors is bounded by the number whose
binary successor weight is at least 90. -/
theorem core45_four_small_exterior_weight_cases {n b : ℕ} {R : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let W (V : Finset ℕ) := ∑ p ∈ V, w p
    let H := R.filter (fun p => 90 ≤ w p)
    R ⊆ S → R.card = 4 → 385 ≤ W R →
      H.Nonempty ∧ W R ≤ 532 ∧
        (H.card = 1 → W R ≤ 408 ∧ (∀ p ∈ H, 118 ≤ w p) ∧ (∀ p ∈ R, 66 ≤ w p) ∧
          (389 ≤ W R → (∀ p ∈ H, 122 ≤ w p) ∧ ∀ p ∈ R, 70 ≤ w p)) ∧
        (H.card = 2 → W R ≤ 453) ∧
        (H.card = 3 → W R ≤ 494) := by
  intro P T S w W H hRS hRCard hLo
  let L := R \ H
  have hHR : H ⊆ R := Finset.filter_subset _ _
  have hHS : H ⊆ S := hHR.trans hRS
  have hLCard : L.card = R.card - H.card := Finset.card_sdiff_of_subset hHR
  have hSum : W L + W H = W R := Finset.sum_sdiff (f := w) hHR
  have hLow (p : ℕ) (hp : p ∈ L) : w p ≤ 89 := by
    obtain ⟨hpR, hpH⟩ := Finset.mem_sdiff.mp hp
    by_contra! hHigh
    exact hpH (Finset.mem_filter.mpr ⟨hpR, by omega⟩)
  have hLowSum {V : Finset ℕ} (hV : V ⊆ L) : W V ≤ 89 * V.card := calc
    W V ≤ ∑ _p ∈ V, 89 := Finset.sum_le_sum fun p hp => hLow p (hV hp)
    _ = 89 * V.card := by simp [Nat.mul_comm]
  have hLowTotal := hLowSum (Finset.Subset.rfl : L ⊆ L)
  have hHNonempty : H.Nonempty := by
    by_contra hNone
    have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hNone
    have hCard := Finset.card_eq_zero.mpr hEmpty
    have hWeight : W H = 0 := by simp only [W, hEmpty, Finset.sum_empty]
    omega
  have hGlobal := core45_small_subset_binary_weight_le (U := R) h hS hm4 he4 hb hCore hRS
  change W R ≤ 126 * R.card + 28 at hGlobal
  have hGlobalCap : W R ≤ 532 := by simpa only [hRCard] using hGlobal
  have hIndividual (p : ℕ) (hp : p ∈ R) : w p ≤ 141 := by
    obtain ⟨hpT, hpSize⟩ := Finset.mem_filter.mp (hRS hp)
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hpT).1
    have hpPrime := Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
    exact small_successor_weight_le_141 hpPrime
      (core45_exterior_mod_three h hS hm4 hb hCore p hpT) hpSize
  refine ⟨hHNonempty, hGlobalCap, ?_, ?_, ?_⟩
  · intro hHOne
    obtain ⟨k, hHSet⟩ := Finset.card_eq_one.mp hHOne
    have hkH : k ∈ H := hHSet.symm ▸ Finset.mem_singleton_self k
    have hkUpper := hIndividual k (hHR hkH)
    have hHWeight : W H = w k := by simp only [W, hHSet, Finset.sum_singleton]
    have hHeavyBound (p : ℕ) (hp : p ∈ H) : W R ≤ w p + 267 := by
      have hEq : p = k := Finset.mem_singleton.mp (hHSet ▸ hp)
      rw [hEq]
      omega
    have hAllBound (p : ℕ) (hp : p ∈ R) : W R ≤ w p + 319 := by
      by_cases hpH : p ∈ H
      · have hBound := hHeavyBound p hpH
        omega
      · have hpL : p ∈ L := Finset.mem_sdiff.mpr ⟨hp, hpH⟩
        have hEraseCard : (L.erase p).card = 2 := by
          rw [Finset.card_erase_of_mem hpL]
          omega
        have hEraseBound := hLowSum (Finset.erase_subset p L)
        have hEraseSum : W (L.erase p) + w p = W L := Finset.sum_erase_add (f := w) L hpL
        omega
    refine ⟨by omega, fun p hp => ?_, fun p hp => ?_, fun hHigher => ⟨?_, ?_⟩⟩
    · have hBound := hHeavyBound p hp
      omega
    · have hBound := hAllBound p hp
      omega
    · intro p hp
      have hBound := hHeavyBound p hp
      omega
    · intro p hp
      have hBound := hAllBound p hp
      omega
  · intro hHTwo
    have hHigh := (core45_small_subset_binary_weight_le_of_card_le_three
      h hS hm4 he4 hb hCore hHS (by omega)).2 (by omega)
    change W H ≤ 126 * H.card + 23 at hHigh
    omega
  · intro hHThree
    have hHigh := (core45_small_subset_binary_weight_le_of_card_le_three
      h hS hm4 he4 hb hCore hHS (by omega)).1
    change W H ≤ 126 * H.card + 27 at hHigh
    omega

#print axioms core45_four_small_exterior_weight_cases

end OMA.Erdos1052Z11FourSmallExteriorWeightCases
