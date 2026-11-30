import Erdos1052Z11NearExactTenPrefixCuts
import Erdos1052Z11PrefixSuccessorCompatibility

namespace OMA.Erdos1052Z11NearPrefixProductsEq

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearFourBounds (near_products_eq)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11PrefixSuccessorCompatibility (successor_quotient_compatible_with_prefix)

/-- The products accumulated along a distinct exterior list are exactly the
products over the enlarged core and that list's underlying finset. -/
theorem near_prefix_products_eq {b c : ℕ} {ys : List ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hNodup : ys.Nodup)
    (hOutside : ∀ y ∈ ys, y ∉ insert c (coreWith2179742219647188991 b)) :
    let D := insert c (coreWith2179742219647188991 b) ∪ ys.toFinset
    nearPrefixProducts b c ys = ((∏ q ∈ D, (q + 1)), ∏ q ∈ D, q) := by
  let C := insert c (coreWith2179742219647188991 b)
  change nearPrefixProducts b c ys = ((∏ q ∈ C ∪ ys.toFinset, (q + 1)), ∏ q ∈ C ∪ ys.toFinset, q)
  induction ys using List.reverseRecOn with
  | nil => simpa [nearPrefixProducts, C] using near_products_eq hb hc
  | append_singleton ys y ih =>
      have hyC := hOutside y (List.mem_append_right _ (by simp))
      obtain ⟨hN, _, hDis⟩ := List.nodup_append'.mp hNodup
      have hyS : y ∉ ys := fun hy => (List.disjoint_iff_ne.mp hDis y hy y (by simp)) rfl
      have hy : y ∉ C ∪ ys.toFinset := fun hMem =>
        (Finset.mem_union.mp hMem).elim hyC (fun h => hyS (List.mem_toFinset.mp h))
      have hStep : C ∪ (ys ++ [y]).toFinset = insert y (C ∪ ys.toFinset) := by
        ext d
        simp [List.toFinset_append, or_comm]
      have hOld := ih hN (fun d hd => hOutside d (List.mem_append_left _ hd))
      have hExt : nearPrefixProducts b c (ys ++ [y]) = extendProducts (nearPrefixProducts b c ys) y := by
        simp [nearPrefixProducts]
      rw [hExt, hOld, hStep]
      simp only [Finset.prod_insert hy, extendProducts, Nat.mul_comm]

/-- The successor divisibility and coprimality tests can use the accumulated pair directly. -/
theorem near_successor_quotient_compatible {P : Finset ℕ} {m e p a b c k : ℕ} {ys : List ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hNodup : ys.Nodup)
    (hOutside : ∀ y ∈ ys, y ∉ insert c (coreWith2179742219647188991 b))
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q) :
    let D := insert c (coreWith2179742219647188991 b) ∪ ys.toFinset
    D ⊆ P → p ∈ P \ D →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ D) →
    p + 1 < 2 ^ (a + 1) → p + 1 < 11 ^ (k + 1) →
    let R := nearPrefixProducts b c ys
    let u := (p + 1) / (p + 1).gcd (2 ^ a * 11 ^ k)
    (u ∣ R.2) ∧ u.Coprime R.1 := by
  dsimp only
  intro hD hp hFactors hTwo hEleven
  rw [near_prefix_products_eq hb hc hNodup hOutside]
  exact successor_quotient_compatible_with_prefix hP E hD hp hFactors hTwo hEleven

#print axioms near_prefix_products_eq
#print axioms near_successor_quotient_compatible

end OMA.Erdos1052Z11NearPrefixProductsEq
