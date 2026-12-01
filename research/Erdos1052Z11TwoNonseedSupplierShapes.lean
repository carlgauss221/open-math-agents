import Mathlib.Data.Finset.Card

namespace OMA.Erdos1052Z11TwoNonseedSupplierShapes

/-- A singleton has an outside supplier. In a pair, the smaller element can
also have the larger element as its supplier. -/
theorem one_or_two_nonseed_supplier_shapes {N G : Finset ℕ}
    (hN : N.Nonempty) (hCount : N.card ≤ 2)
    (hNext : ∀ p ∈ N, ∃ q ∈ G, p + 1 ≤ q ∧ p ∣ q + 1) :
    (∃ r, N = {r} ∧ ∃ y ∈ G \ N, r < y ∧ r ∣ y + 1) ∨
      ∃ r q, r < q ∧ N = {r, q} ∧ ∃ y ∈ G \ N, q < y ∧ q ∣ y + 1 ∧
        (r ∣ q + 1 ∨ ∃ z ∈ G \ N, r < z ∧ r ∣ z + 1) := by
  have hPos := Finset.card_pos.mpr hN
  by_cases hOne : N.card = 1
  · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hOne
    obtain ⟨y, hyG, hry, hyDvd⟩ := hNext r (Finset.mem_singleton_self r)
    refine Or.inl ⟨r, rfl, y, Finset.mem_sdiff.mpr ⟨hyG, ?_⟩, by omega, hyDvd⟩
    simp only [Finset.mem_singleton]
    omega
  · have hTwo : N.card = 2 := by omega
    obtain ⟨a, b, hab, hPair⟩ := Finset.card_eq_two.mp hTwo
    obtain ⟨r, q, hrq, hOrdered⟩ : ∃ r q, r < q ∧ N = {r, q} := by
      rcases lt_or_gt_of_ne hab with hLt | hGt
      · exact ⟨a, b, hLt, hPair⟩
      · exact ⟨b, a, hGt, hPair.trans (Finset.pair_comm a b)⟩
    rw [hOrdered] at hNext ⊢
    obtain ⟨y, hyG, hqy, hyDvd⟩ := hNext q (by simp)
    have hyOut : y ∈ G \ ({r, q} : Finset ℕ) := by
      refine Finset.mem_sdiff.mpr ⟨hyG, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    refine Or.inr ⟨r, q, hrq, rfl, y, hyOut, by omega, hyDvd, ?_⟩
    obtain ⟨z, hzG, hrz, hzDvd⟩ := hNext r (by simp)
    by_cases hzq : z = q
    · exact Or.inl (hzq ▸ hzDvd)
    · refine Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨hzG, ?_⟩, by omega, hzDvd⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega

#print axioms one_or_two_nonseed_supplier_shapes

end OMA.Erdos1052Z11TwoNonseedSupplierShapes
