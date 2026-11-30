import Erdos1052Z11NearExactTenPrefixCuts
import Mathlib.Data.List.Induction
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSixthSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourBounds (nearProducts near_products_eq near_weight_eq extend_weight_eq)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open private W from Erdos1052Z11Without240283

/-- An exterior prefix of distinct primes extends the unreduced abundance products. -/
theorem near_prefix_products_data {b c : ℕ} {P : Finset ℕ} {xs : List ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hDistinct : xs.Nodup)
    (hOutside : ∀ x ∈ xs, x ∈ P \ insert c (coreWith2179742219647188991 b)) :
    let R := nearPrefixProducts b c xs
    0 < R.2 ∧
      (∏ x ∈ insert c (coreWith2179742219647188991 b) ∪ xs.toFinset, W x) = (R.1 : ℚ) / R.2 := by
  let D := insert c (coreWith2179742219647188991 b)
  induction xs using List.reverseRecOn with
  | nil =>
      have hDen : 0 < (nearProducts b c).2 := by
        rw [near_products_eq hb hc]
        exact Finset.prod_pos fun x hx => (hP x (hD hx)).1.pos
      exact ⟨hDen, by simpa [nearPrefixProducts] using near_weight_eq hb hc hP hD⟩
  | append_singleton ys y ih =>
      obtain ⟨hYp, hYd⟩ := Finset.mem_sdiff.mp
        (hOutside y (List.mem_append_right _ (by simp)))
      have hOld (x : ℕ) (hx : x ∈ ys) :
          x ∈ P \ D := hOutside x (List.mem_append_left _ hx)
      obtain ⟨hYnodup, _, hDisjoint⟩ := List.nodup_append'.mp hDistinct
      have hYnot : y ∉ ys := by
        intro hy
        exact (List.disjoint_iff_ne.mp hDisjoint y hy y (by simp)) rfl
      have hYout : y ∉ D ∪ ys.toFinset := by
        simpa [Finset.mem_union, List.mem_toFinset, hYd, hYnot]
      obtain ⟨hDen, hW⟩ := ih hYnodup hOld
      have hPos := (hP y hYp).1.pos
      have hUnion : D ∪ (ys ++ [y]).toFinset = insert y (D ∪ ys.toFinset) := by
        ext x
        simp [List.toFinset_append, or_comm]
      change 0 < (nearPrefixProducts b c (ys ++ [y])).2 ∧
        (∏ x ∈ D ∪ (ys ++ [y]).toFinset, W x) = _
      rw [hUnion]
      simpa [nearPrefixProducts, List.foldl_append, extendProducts] using
        And.intro (Nat.mul_pos hDen hPos) (extend_weight_eq hPos hYout hW)

end OMA.Erdos1052Z11NearExactTenSixthSupport
