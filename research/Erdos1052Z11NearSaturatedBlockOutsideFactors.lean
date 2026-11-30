import Erdos1052Z11SeparateListFactorsOutsidePrefix
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSaturatedBlockOutsideFactors

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11SeparateListFactorsOutsidePrefix (separate_list_factors_outside_prefix)
open private exists_factor_outside_prefix from Erdos1052Z11SeparateListFactorsOutsidePrefix

/-- A binary block with only one prime outside the prefix contributes a large
prime. The budget charges one extra position for each remaining binary block. -/
theorem binary_large_factors_of_block_budget {S U : Finset ℕ} {A B : List ℕ} {L : ℕ}
    (hU : U ⊆ S) (hS : ∀ p ∈ S, p.Prime)
    (hDvd : (A ++ B).prod ∣ ∏ p ∈ S, p) (hLarge : ∀ d ∈ A ++ B, (∏ p ∈ U, p) < d)
    (hBinaryLarge : ∀ a ∈ A, L * (∏ p ∈ U, p) < a) :
    ∃ V ⊆ S \ U, A.length + (A ++ B).length ≤ V.card + (S \ U).card ∧
      ∀ p ∈ V, p ∣ A.prod ∧ L < p := by
  induction A generalizing S with
  | nil =>
    simp only [List.nil_append] at hDvd hLarge
    obtain ⟨V, hV, hCard, _⟩ := separate_list_factors_outside_prefix hU hS hDvd hLarge
    refine ⟨∅, Finset.empty_subset _, ?_, fun p hp => (Finset.notMem_empty p hp).elim⟩
    simpa only [List.length_nil, List.nil_append, Finset.card_empty, Nat.zero_add, ← hCard]
      using Finset.card_le_card hV
  | cons a tail ih =>
    let X := (S \ U).filter (fun p => p ∣ a)
    have hX : X ⊆ S \ U := Finset.filter_subset _ _
    have hXS : X ⊆ S := fun p hp => (Finset.mem_sdiff.mp (hX hp)).1
    have hXCard := Finset.card_le_card hX
    have hPair : a * (tail ++ B).prod ∣ ∏ p ∈ S, p := by
      simpa only [List.cons_append, List.prod_cons] using hDvd
    have haDvd : a ∣ ∏ p ∈ S, p := (dvd_mul_right a (tail ++ B).prod).trans hPair
    obtain ⟨p, hp, hpa⟩ := exists_factor_outside_prefix hU hS haDvd
      (hLarge a (List.mem_append_left _ List.mem_cons_self))
    have hpX : p ∈ X := Finset.mem_filter.mpr ⟨hp, hpa⟩
    have hXPos := Finset.card_pos.mpr ⟨p, hpX⟩
    have hCo := coprime_of_mul_dvd_prime_product hS hPair
    have hTailDvd : (tail ++ B).prod ∣ ∏ q ∈ S \ X, q := by
      have hTailCo : (tail ++ B).prod.Coprime (∏ q ∈ X, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        exact (hCo.coprime_dvd_left (Finset.mem_filter.mp hq).2).symm
      apply hTailCo.dvd_of_dvd_mul_right
      rw [Finset.prod_sdiff hXS]
      exact (dvd_mul_left (tail ++ B).prod a).trans hPair
    have hUPreserved : U ⊆ S \ X := fun q hq =>
      Finset.mem_sdiff.mpr ⟨hU hq, fun hqX => (Finset.mem_sdiff.mp (hX hqX)).2 hq⟩
    obtain ⟨V, hV, hBudget, hFactors⟩ := ih hUPreserved
      (fun q hq => hS q (Finset.mem_sdiff.mp hq).1) hTailDvd
      (fun d hd => hLarge d (by simpa only [List.cons_append] using List.mem_cons_of_mem a hd))
      (fun d hd => hBinaryLarge d (List.mem_cons_of_mem a hd))
    have hTailSlots : (S \ X) \ U = (S \ U) \ X := by
      ext q
      simp only [Finset.mem_sdiff]
      tauto
    rw [hTailSlots, Finset.card_sdiff_of_subset hX] at hBudget
    have hVOriginal : V ⊆ S \ U := fun q hq => by
      obtain ⟨hqS, hqU⟩ := Finset.mem_sdiff.mp (hV hq)
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hqS).1, hqU⟩
    have hTailFactors (q : ℕ) (hq : q ∈ V) : q ∣ (a :: tail).prod ∧ L < q := by
      obtain ⟨hqDvd, hqLarge⟩ := hFactors q hq
      exact ⟨hqDvd.trans (dvd_mul_left tail.prod a), hqLarge⟩
    by_cases hOne : X.card = 1
    · have hXEq : X = {p} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hpX)
        rw [hOne, Finset.card_singleton]
      have hOtherCo : a.Coprime (∏ q ∈ (S \ U) \ X, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        obtain ⟨hqOut, hqX⟩ := Finset.mem_sdiff.mp hq
        have hqPrime := hS q (Finset.mem_sdiff.mp hqOut).1
        exact (hqPrime.coprime_iff_not_dvd.mpr (fun hqa => hqX (Finset.mem_filter.mpr ⟨hqOut, hqa⟩))).symm
      have haBound : a ∣ (∏ q ∈ X, q) * (∏ q ∈ U, q) := by
        apply hOtherCo.dvd_of_dvd_mul_left
        rw [← Nat.mul_assoc, Finset.prod_sdiff hX, Finset.prod_sdiff hU]
        exact haDvd
      rw [hXEq, Finset.prod_singleton] at haBound
      have hUPos : 0 < ∏ q ∈ U, q := Finset.prod_pos fun q hq => (hS q (hU hq)).pos
      have hpPrime := hS p (Finset.mem_sdiff.mp hp).1
      have hpLarge : L < p := Nat.lt_of_mul_lt_mul_right ((hBinaryLarge a List.mem_cons_self).trans_le
        (Nat.le_of_dvd (Nat.mul_pos hpPrime.pos hUPos) haBound))
      have hpV : p ∉ V := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hV h)).1).2 hpX
      refine ⟨insert p V, Finset.insert_subset hp hVOriginal, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hpV]
        simp only [List.cons_append, List.length_cons]
        omega
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact ⟨hpa.trans (dvd_mul_right a tail.prod), hpLarge⟩
        · exact hTailFactors q hq
    · refine ⟨V, hVOriginal, ?_, hTailFactors⟩
      simp only [List.cons_append, List.length_cons]
      omega

/-- Four large binary blocks leave at least three large binary primes when
there is at most one surplus prime outside the prefix. -/
theorem three_large_binary_factors_of_near_saturation {S U : Finset ℕ} {A B : List ℕ} {L : ℕ}
    (hU : U ⊆ S) (hS : ∀ p ∈ S, p.Prime) (hCount : (S \ U).card ≤ (A ++ B).length + 1)
    (hDvd : (A ++ B).prod ∣ ∏ p ∈ S, p) (hLarge : ∀ d ∈ A ++ B, (∏ p ∈ U, p) < d)
    (hBinaryLarge : ∀ a ∈ A, L * (∏ p ∈ U, p) < a) (hLen : 4 ≤ A.length) :
    ∃ V ⊆ S \ U, 3 ≤ V.card ∧ ∀ p ∈ V, p ∣ A.prod ∧ L < p := by
  obtain ⟨V, hV, hBudget, hFactors⟩ := binary_large_factors_of_block_budget hU hS hDvd hLarge hBinaryLarge
  exact ⟨V, hV, by omega, hFactors⟩

end OMA.Erdos1052Z11NearSaturatedBlockOutsideFactors
