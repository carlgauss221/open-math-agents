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

/-- If each binary block exceeds the prefix product times `L^(k+1)`, then each
block contributes a distinct prime above `L` despite `k` surplus positions. -/
theorem all_large_binary_factors_of_block_budget {S U : Finset ℕ}
    {A B : List ℕ} {L k : ℕ}
    (hU : U ⊆ S) (hS : ∀ p ∈ S, p.Prime) (hCount : (S \ U).card ≤ (A ++ B).length + k)
    (hDvd : (A ++ B).prod ∣ ∏ p ∈ S, p) (hLarge : ∀ d ∈ A ++ B, (∏ p ∈ U, p) < d)
    (hBinaryLarge : ∀ a ∈ A, L ^ (k + 1) * (∏ p ∈ U, p) < a) :
    ∃ G ⊆ S \ U, G.card = A.length ∧ ∀ p ∈ G, p ∣ A.prod ∧ L < p := by
  induction A generalizing S with
  | nil => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | cons a tail ih =>
    let X := (S \ U).filter (fun p => p ∣ a)
    have hX : X ⊆ S \ U := Finset.filter_subset _ _
    have hXS : X ⊆ S := fun p hp => (Finset.mem_sdiff.mp (hX hp)).1
    have hXCard := Finset.card_le_card hX
    simp only [List.cons_append, List.length_cons] at hCount
    have hPair : a * (tail ++ B).prod ∣ ∏ p ∈ S, p := by
      simpa only [List.cons_append, List.prod_cons] using hDvd
    have haDvd : a ∣ ∏ p ∈ S, p := (dvd_mul_right a (tail ++ B).prod).trans hPair
    obtain ⟨x, hx, hxa⟩ := exists_factor_outside_prefix hU hS haDvd
      (hLarge a (List.mem_append_left _ List.mem_cons_self))
    have hxX : x ∈ X := Finset.mem_filter.mpr ⟨hx, hxa⟩
    have hXPos := Finset.card_pos.mpr ⟨x, hxX⟩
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
    have hSPreserved (q : ℕ) (hq : q ∈ S \ X) : q.Prime :=
      hS q (Finset.mem_sdiff.mp hq).1
    have hTailLarge (d : ℕ) (hd : d ∈ tail ++ B) : (∏ q ∈ U, q) < d :=
      hLarge d (by simpa only [List.cons_append] using List.mem_cons_of_mem a hd)
    have hTailSlots : ((S \ X) \ U).card = (S \ U).card - X.card := by
      have hSet : (S \ X) \ U = (S \ U) \ X := by
        ext q
        simp only [Finset.mem_sdiff]
        tauto
      rw [hSet, Finset.card_sdiff_of_subset hX]
    have hTailLower : (tail ++ B).length ≤ ((S \ X) \ U).card := by
      obtain ⟨V, hV, hVCard, _⟩ := separate_list_factors_outside_prefix hUPreserved hSPreserved hTailDvd hTailLarge
      exact hVCard ▸ Finset.card_le_card hV
    have hXBound : X.card ≤ k + 1 := by omega
    have hTailBudget : ((S \ X) \ U).card ≤ (tail ++ B).length + k := by omega
    have haSupport : a ∣ (∏ q ∈ X, q) * (∏ q ∈ U, q) := by
      have hOtherCo : a.Coprime (∏ q ∈ (S \ U) \ X, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        obtain ⟨hqOut, hqX⟩ := Finset.mem_sdiff.mp hq
        have hqPrime := hS q (Finset.mem_sdiff.mp hqOut).1
        exact (hqPrime.coprime_iff_not_dvd.mpr (fun hqa => hqX (Finset.mem_filter.mpr ⟨hqOut, hqa⟩))).symm
      apply hOtherCo.dvd_of_dvd_mul_left
      rw [← Nat.mul_assoc, Finset.prod_sdiff hX, Finset.prod_sdiff hU]
      exact haDvd
    obtain ⟨p, hp, hpLarge⟩ : ∃ p ∈ X, L < p := by
      by_contra hNo
      have hSmall (q : ℕ) (hq : q ∈ X) : q ≤ L :=
        le_of_not_gt fun hqLarge => hNo ⟨q, hq, hqLarge⟩
      have hL : 0 < L := (hS x (hXS hxX)).pos.trans_le (hSmall x hxX)
      have hProd : (∏ q ∈ X, q) ≤ L ^ (k + 1) := calc
        _ ≤ ∏ _q ∈ X, L := Finset.prod_le_prod' hSmall
        _ = L ^ X.card := Finset.prod_const _
        _ ≤ L ^ (k + 1) := Nat.pow_le_pow_right hL hXBound
      have hPos : 0 < (∏ q ∈ X, q) * (∏ q ∈ U, q) :=
        Nat.mul_pos (Finset.prod_pos fun q hq => (hS q (hXS hq)).pos)
          (Finset.prod_pos fun q hq => (hS q (hU hq)).pos)
      exact (hBinaryLarge a List.mem_cons_self).not_ge
        ((Nat.le_of_dvd hPos haSupport).trans (Nat.mul_le_mul_right _ hProd))
    obtain ⟨G, hG, hGCard, hGFactors⟩ := ih hUPreserved hSPreserved hTailBudget hTailDvd hTailLarge
      (fun d hd => hBinaryLarge d (List.mem_cons_of_mem a hd))
    have hGOriginal : G ⊆ S \ U := fun q hq => by
      obtain ⟨hqS, hqU⟩ := Finset.mem_sdiff.mp (hG hq)
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hqS).1, hqU⟩
    have hpG : p ∉ G := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hG h)).1).2 hp
    refine ⟨insert p G, Finset.insert_subset (hX hp) hGOriginal, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hpG, hGCard, List.length_cons]
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨((Finset.mem_filter.mp hp).2).trans (dvd_mul_right a tail.prod), hpLarge⟩
      · obtain ⟨hqDvd, hqLarge⟩ := hGFactors q hq
        exact ⟨hqDvd.trans (dvd_mul_left tail.prod a), hqLarge⟩

end OMA.Erdos1052Z11NearSaturatedBlockOutsideFactors
