import Erdos1052Z11SeparateListFactorsOutsidePrefix
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SaturatedBlockOutsideFactors

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11SeparateListFactorsOutsidePrefix (separate_list_factors_outside_prefix)
open private exists_factor_outside_prefix from Erdos1052Z11SeparateListFactorsOutsidePrefix

/-- At saturation, each block can contain just one prime outside the prefix. -/
theorem saturated_block_outside_factor {S U : Finset ℕ} {D : List ℕ} {a : ℕ}
    (hU : U ⊆ S) (hS : ∀ p ∈ S, p.Prime) (hCount : (S \ U).card = D.length)
    (hDvd : D.prod ∣ ∏ p ∈ S, p) (hLarge : ∀ d ∈ D, (∏ p ∈ U, p) < d) (ha : a ∈ D) :
    ∃ p ∈ S \ U, p ∣ a ∧ a ∣ p * (∏ q ∈ U, q) ∧
      ∀ q ∈ S \ U, q ∣ a → q = p := by
  let rest := D.erase a
  have hPair : a * rest.prod ∣ ∏ p ∈ S, p := by
    simpa only [rest, List.prod_erase ha] using hDvd
  have haDvd : a ∣ ∏ p ∈ S, p := (dvd_mul_right a rest.prod).trans hPair
  obtain ⟨p, hp, hpa⟩ := exists_factor_outside_prefix hU hS haDvd (hLarge a ha)
  obtain ⟨V, hV, hVCard, hVProd⟩ := separate_list_factors_outside_prefix hU hS
    ((dvd_mul_left rest.prod a).trans hPair)
    (fun d hd => hLarge d (List.mem_of_mem_erase hd))
  have hVSub : V ⊆ S := fun q hq => (Finset.mem_sdiff.mp (hV hq)).1
  have hCoprime := coprime_of_mul_dvd_prime_product hS hPair
  have hMissing (q : ℕ) (hqa : q ∣ a) : q ∉ V := by
    intro hq
    have hqPrime := hS q (hVSub hq)
    have hqCoprime := hCoprime.coprime_dvd_left hqa
    exact (hqPrime.coprime_iff_not_dvd.mp hqCoprime) (hVProd q hq)
  have hpV : p ∉ V := hMissing p hpa
  have hCover : insert p V = S \ U := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hp hV)
    rw [Finset.card_insert_of_notMem hpV, hVCard, hCount]
    have hPos := List.length_pos_of_mem ha
    rw [show rest.length = D.length - 1 from List.length_erase_of_mem ha]
    omega
  have hRemainder : S \ V = insert p U := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨hqS, hqV⟩
      by_cases hqU : q ∈ U
      · exact Or.inr hqU
      · have hOut : q ∈ S \ U := Finset.mem_sdiff.mpr ⟨hqS, hqU⟩
        exact Or.inl ((Finset.mem_insert.mp (hCover.symm ▸ hOut)).resolve_right hqV)
    · rintro (rfl | hqU)
      · exact ⟨(Finset.mem_sdiff.mp hp).1, hpV⟩
      · exact ⟨hU hqU, fun hqV => (Finset.mem_sdiff.mp (hV hqV)).2 hqU⟩
  have hExcludeV : a.Coprime (∏ q ∈ V, q) := by
    apply Nat.Coprime.prod_right
    intro q hq
    exact ((hS q (hVSub hq)).coprime_iff_not_dvd.mpr (fun hqa => hMissing q hqa hq)).symm
  have hRem : a ∣ ∏ q ∈ S \ V, q := by
    apply hExcludeV.dvd_of_dvd_mul_right
    rw [Finset.prod_sdiff hVSub]
    exact haDvd
  rw [hRemainder, Finset.prod_insert (Finset.mem_sdiff.mp hp).2] at hRem
  refine ⟨p, hp, hpa, hRem, ?_⟩
  intro q hq hqa
  exact (Finset.mem_insert.mp (hCover.symm ▸ hq)).resolve_right (hMissing q hqa)

/-- Two large binary blocks in a saturated partition force two distinct large divisors. -/
theorem saturated_two_large_binary_factors {S U : Finset ℕ} {A B : List ℕ} {L : ℕ}
    (hU : U ⊆ S) (hS : ∀ p ∈ S, p.Prime) (hCount : (S \ U).card = (A ++ B).length)
    (hDvd : (A ++ B).prod ∣ ∏ p ∈ S, p) (hLarge : ∀ d ∈ A ++ B, (∏ p ∈ U, p) < d)
    (hBinaryLarge : ∀ a ∈ A, L * (∏ p ∈ U, p) < a) (hLen : 2 ≤ A.length) :
    ∃ p ∈ S \ U, ∃ q ∈ S \ U, p ≠ q ∧ p ∣ A.prod ∧ q ∣ A.prod ∧ L < p ∧ L < q := by
  cases A with
  | nil => simp at hLen
  | cons a tail =>
    cases tail with
    | nil => simp at hLen
    | cons d rest =>
      have ha : a ∈ a :: d :: rest := List.mem_cons_self
      have hd : d ∈ a :: d :: rest := List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨p, hp, hpa, haBound, _⟩ := saturated_block_outside_factor hU hS hCount hDvd hLarge
        (List.mem_append_left _ ha)
      obtain ⟨q, hq, hqd, hdBound, _⟩ := saturated_block_outside_factor hU hS hCount hDvd hLarge
        (List.mem_append_left _ hd)
      have hpPrime := hS p (Finset.mem_sdiff.mp hp).1
      have hqPrime := hS q (Finset.mem_sdiff.mp hq).1
      have hPair : a * d ∣ ∏ x ∈ S, x := by
        have hFront : a * d ∣ ((a :: d :: rest) ++ B).prod := by
          rw [List.cons_append, List.cons_append, List.prod_cons, List.prod_cons, ← Nat.mul_assoc]
          exact dvd_mul_right _ _
        exact hFront.trans hDvd
      have hNe : p ≠ q := by
        intro hEq
        have hCoprime := (coprime_of_mul_dvd_prime_product hS hPair).coprime_dvd_left hpa
        exact (hpPrime.coprime_iff_not_dvd.mp hCoprime) (hEq.symm ▸ hqd)
      have hUPos : 0 < ∏ x ∈ U, x := Finset.prod_pos fun x hx => (hS x (hU hx)).pos
      have hpBig : L < p := Nat.lt_of_mul_lt_mul_right ((hBinaryLarge a ha).trans_le
        (Nat.le_of_dvd (Nat.mul_pos hpPrime.pos hUPos) haBound))
      have hqBig : L < q := Nat.lt_of_mul_lt_mul_right ((hBinaryLarge d hd).trans_le
        (Nat.le_of_dvd (Nat.mul_pos hqPrime.pos hUPos) hdBound))
      exact ⟨p, hp, q, hq, hNe, hpa.trans (List.dvd_prod ha), hqd.trans (List.dvd_prod hd), hpBig, hqBig⟩

end OMA.Erdos1052Z11SaturatedBlockOutsideFactors
