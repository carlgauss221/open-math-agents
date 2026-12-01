import Mathlib

namespace OMA.Erdos1052Z11BoundedSubsetProducts

open scoped BigOperators

/-- Enumerate products of a sublist with the unused product budget propagated
through the recursion. -/
def subsetProductsAtMost : List ℕ → ℕ → List ℕ
  | [], cap => if 1 ≤ cap then [1] else []
  | a :: as, cap => subsetProductsAtMost as cap ++
      (subsetProductsAtMost as (cap / a)).map (a * ·)

/-- A bounded product of a subset of positive list entries is enumerated. -/
theorem subset_prod_mem_of_le {xs : List ℕ} {F : Finset ℕ} {cap : ℕ}
    (hPos : ∀ x ∈ xs, 0 < x) (hSub : F ⊆ xs.toFinset) (hCap : (∏ f ∈ F, f) ≤ cap) :
    (∏ f ∈ F, f) ∈ subsetProductsAtMost xs cap := by
  induction xs generalizing F cap with
  | nil =>
    have hEmpty : F = ∅ := Finset.subset_empty.mp (by simpa only [List.toFinset_nil] using hSub)
    subst F
    simp only [Finset.prod_empty] at hCap ⊢
    simp [subsetProductsAtMost, hCap]
  | cons a xs ih =>
    have hTailPos : ∀ x ∈ xs, 0 < x := fun x hx => hPos x (List.mem_cons_of_mem _ hx)
    simp only [subsetProductsAtMost, List.mem_append]
    by_cases ha : a ∈ F
    · have hErase : F.erase a ⊆ xs.toFinset := by
        intro x hx
        obtain ⟨hNe, hxF⟩ := Finset.mem_erase.mp hx
        have hList := List.mem_toFinset.mp (hSub hxF)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hList).resolve_left hNe)
      have hA : 0 < a := hPos a (by simp)
      have hMul : a * (∏ x ∈ F.erase a, x) = ∏ x ∈ F, x := Finset.mul_prod_erase F (fun x : ℕ => x) ha
      have hBound : (∏ x ∈ F.erase a, x) ≤ cap / a :=
        (Nat.le_div_iff_mul_le hA).mpr (by rw [Nat.mul_comm, hMul]; exact hCap)
      exact Or.inr (List.mem_map.mpr ⟨_, ih hTailPos hErase hBound, hMul⟩)
    · have hTail : F ⊆ xs.toFinset := by
        intro x hx
        have hList := List.mem_toFinset.mp (hSub hx)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hList).resolve_left (fun he => ha (he ▸ hx)))
      exact Or.inl (ih hTailPos hTail hCap)

#print axioms subset_prod_mem_of_le

end OMA.Erdos1052Z11BoundedSubsetProducts
