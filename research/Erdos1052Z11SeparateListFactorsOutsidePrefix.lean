import Erdos1052Z11ExteriorSeedQuotients

namespace OMA.Erdos1052Z11SeparateListFactorsOutsidePrefix

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)

private theorem exists_factor_outside_prefix {T U : Finset ℕ} {d : ℕ}
    (hU : U ⊆ T) (hT : ∀ p ∈ T, p.Prime)
    (hDvd : d ∣ ∏ p ∈ T, p) (hLarge : (∏ p ∈ U, p) < d) :
    ∃ p ∈ T \ U, p ∣ d := by
  by_contra hNone
  have hExcept : d.Coprime (∏ p ∈ T \ U, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((hT p (Finset.mem_sdiff.mp hp).1).coprime_iff_not_dvd.mpr
      (fun hpd => hNone ⟨p, hp, hpd⟩)).symm
  have hDvdU : d ∣ ∏ p ∈ U, p := by
    apply hExcept.dvd_of_dvd_mul_left
    rw [Finset.prod_sdiff hU]
    exact hDvd
  have hPos : 0 < ∏ p ∈ U, p := Finset.prod_pos fun p hp => (hT p (hU hp)).pos
  exact hLarge.not_ge (Nat.le_of_dvd hPos hDvdU)

/-- Blocks larger than the prefix product require distinct prime factors outside the prefix. -/
theorem separate_list_factors_outside_prefix {T U : Finset ℕ} {D : List ℕ}
    (hU : U ⊆ T) (hT : ∀ p ∈ T, p.Prime)
    (hDvd : D.prod ∣ ∏ p ∈ T, p) (hLarge : ∀ d ∈ D, (∏ p ∈ U, p) < d) :
    ∃ V ⊆ T \ U, V.card = D.length ∧ ∀ p ∈ V, p ∣ D.prod := by
  induction D generalizing T with
  | nil => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | cons d tail ih =>
    rw [List.prod_cons] at hDvd
    obtain ⟨p, hp, hpd⟩ := exists_factor_outside_prefix hU hT
      ((dvd_mul_right d tail.prod).trans hDvd) (hLarge d List.mem_cons_self)
    obtain ⟨hpT, hpOut⟩ := Finset.mem_sdiff.mp hp
    have hTailCoprime : tail.prod.Coprime p :=
      ((coprime_of_mul_dvd_prime_product hT hDvd).coprime_dvd_left hpd).symm
    have hTailDvd : tail.prod ∣ ∏ q ∈ T.erase p, q := by
      apply hTailCoprime.dvd_of_dvd_mul_left
      rw [Finset.mul_prod_erase T (fun q : ℕ => q) hpT]
      exact (dvd_mul_left tail.prod d).trans hDvd
    have hUPreserved : U ⊆ T.erase p := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hEq => hpOut (hEq ▸ hx), hU hx⟩
    have hErase := Finset.erase_subset p T
    obtain ⟨V, hV, hVCard, hVDvd⟩ := ih hUPreserved
      (fun q hq => hT q (hErase hq)) hTailDvd (fun x hx => hLarge x (List.mem_cons_of_mem _ hx))
    have hpNotV : p ∉ V := fun hpV => Finset.notMem_erase p T (Finset.mem_sdiff.mp (hV hpV)).1
    have hVSubset : V ⊆ T \ U := by
      intro x hx
      obtain ⟨hxErase, hxU⟩ := Finset.mem_sdiff.mp (hV hx)
      exact Finset.mem_sdiff.mpr ⟨hErase hxErase, hxU⟩
    refine ⟨insert p V, Finset.insert_subset hp hVSubset, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hpNotV, hVCard, List.length_cons]
    · intro x hx
      rw [List.prod_cons]
      rcases Finset.mem_insert.mp hx with rfl | hxV
      · exact hpd.trans (dvd_mul_right d tail.prod)
      · exact (hVDvd x hxV).trans (dvd_mul_left tail.prod d)

end OMA.Erdos1052Z11SeparateListFactorsOutsidePrefix
