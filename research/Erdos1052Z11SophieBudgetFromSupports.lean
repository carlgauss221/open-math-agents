import Erdos1052Z11SophieSourceBudget
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OMA.Erdos1052Z11SophieSourceBudget

open scoped BigOperators

private theorem ordinary_product_budget {F S L J R : Finset ℕ}
    (hOrdPos : ∀ x ∈ F ∪ S, 0 < x) (hFS : Disjoint F S)
    (hL : L ⊆ S) (hJ : J ⊆ S) (hLJ : Disjoint L J)
    (hR : R ⊆ F ∪ (S \ (L ∪ J))) :
    (∏ x ∈ R, x) * (∏ x ∈ L, x) * (∏ x ∈ J, x) ≤
      (∏ x ∈ F, x) * ∏ x ∈ S, x := by
  have hLJS : L ∪ J ⊆ S := Finset.union_subset hL hJ
  have hRLJ : Disjoint R (L ∪ J) := by
    refine Finset.disjoint_left.mpr fun x hxR hxLJ => ?_
    rcases Finset.mem_union.mp (hR hxR) with hxF | hxS
    · exact Finset.disjoint_left.mp hFS hxF (hLJS hxLJ)
    · exact (Finset.mem_sdiff.mp hxS).2 hxLJ
  have hSub : R ∪ (L ∪ J) ⊆ F ∪ S := Finset.union_subset
    (hR.trans (Finset.union_subset_union (Finset.Subset.refl F) Finset.sdiff_subset))
    (hLJS.trans Finset.subset_union_right)
  rw [Nat.mul_assoc, ← Finset.prod_union hLJ, ← Finset.prod_union hRLJ, ← Finset.prod_union hFS]
  exact Finset.prod_le_prod_of_subset_of_one_le' hSub (fun x hx _ => hOrdPos x hx)

/-- Disjoint ordinary successor support uses the free core and the small
exterior factors excluded from the two seeds. Multiplying by the consumed
small seed factors bounds each successor and the product of all three. -/
theorem source_inequalities_of_support {F S L J Rp Rq Ru : Finset ℕ}
    {p q u s t v a b c l j i cap : ℕ}
    (hOrdPos : ∀ x ∈ F ∪ S, 0 < x) (hFS : Disjoint F S)
    (hL : L ⊆ S) (hJ : J ⊆ S) (hLJ : Disjoint L J)
    (hpR : Rp ⊆ F ∪ (S \ (L ∪ J)))
    (hqR : Rq ⊆ F ∪ (S \ (L ∪ J)))
    (huR : Ru ⊆ F ∪ (S \ (L ∪ J)))
    (hpq : Disjoint Rp Rq) (hpu : Disjoint Rp Ru) (hqu : Disjoint Rq Ru)
    (hpShape : p + 1 = 2 * 11 ^ a * ∏ x ∈ Rp, x)
    (hqShape : q + 1 = 2 * 11 ^ b * ∏ x ∈ Rq, x)
    (huShape : u + 1 = 2 * 11 ^ c * ∏ x ∈ Ru, x)
    (hLProd : (∏ x ∈ L, x) = s * t) (hJProd : (∏ x ∈ J, x) = v)
    (hCap : (∏ x ∈ S, x) ≤ 10 ^ cap)
    (hs : 0 < s) (ht : exteriorFloor ^ (l - i) ≤ t)
    (hv : exteriorFloor ^ j ≤ v) (hq : 0 < q) (hu : 0 < u) :
    (p * s) * exteriorFloor ^ (l - i + j) <
      2 * (∏ x ∈ F, x) * 10 ^ cap * 11 ^ a ∧
    (p * s) * (q * u * t) * exteriorFloor ^ j <
      8 * (∏ x ∈ F, x) * 10 ^ cap * 11 ^ (a + (b + c)) := by
  have hPosPow (n : ℕ) : 0 < exteriorFloor ^ n :=
    Nat.pow_pos (by decide : 0 < exteriorFloor)
  have htPos := (hPosPow _).trans_le ht
  have hvPos := (hPosPow _).trans_le hv
  have hOrd {R : Finset ℕ} (hR : R ⊆ F ∪ (S \ (L ∪ J))) :
      (∏ x ∈ R, x) * (s * t) * v ≤ (∏ x ∈ F, x) * 10 ^ cap := by
    have h := ordinary_product_budget hOrdPos hFS hL hJ hLJ hR
    rw [hLProd, hJProd] at h
    exact h.trans (Nat.mul_le_mul_left _ hCap)
  have hThree : Disjoint Rp (Rq ∪ Ru) := Finset.disjoint_union_right.mpr ⟨hpq, hpu⟩
  have hUnion := hOrd (Finset.union_subset hpR (Finset.union_subset hqR huR))
  have hSingleLeft : (p * s) * exteriorFloor ^ (l - i + j) < (p + 1) * (s * t) * v := calc
    _ ≤ (p * s) * (t * v) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ht hv)
    _ = p * ((s * t) * v) := by ac_rfl
    _ < (p + 1) * ((s * t) * v) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self p) (Nat.mul_pos (Nat.mul_pos hs htPos) hvPos)
    _ = _ := by ac_rfl
  have hTripleLeft : (p * s) * (q * u * t) * exteriorFloor ^ j <
      (p + 1) * ((q + 1) * (u + 1)) * (s * t) * v := calc
    _ ≤ (p * s) * (q * u * t) * v := Nat.mul_le_mul_left _ hv
    _ = p * ((q * u) * ((s * t) * v)) := by ac_rfl
    _ < (p + 1) * ((q * u) * ((s * t) * v)) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self p)
        (Nat.mul_pos (Nat.mul_pos hq hu) (Nat.mul_pos (Nat.mul_pos hs htPos) hvPos))
    _ ≤ (p + 1) * (((q + 1) * (u + 1)) * ((s * t) * v)) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ u)))
    _ = _ := by ac_rfl
  constructor
  · refine hSingleLeft.trans_le ?_
    calc
      _ = (2 * 11 ^ a) * ((∏ x ∈ Rp, x) * (s * t) * v) := by rw [hpShape]; ac_rfl
      _ ≤ (2 * 11 ^ a) * ((∏ x ∈ F, x) * 10 ^ cap) := Nat.mul_le_mul_left _ (hOrd hpR)
      _ = _ := by ac_rfl
  · refine hTripleLeft.trans_le ?_
    calc
      _ = (8 * 11 ^ (a + (b + c))) * ((∏ x ∈ Rp ∪ (Rq ∪ Ru), x) * (s * t) * v) := by
        rw [hpShape, hqShape, huShape, Finset.prod_union hThree, Finset.prod_union hqu,
          Nat.pow_add, Nat.pow_add, show (8 : ℕ) = 2 * (2 * 2) by decide]
        ac_rfl
      _ ≤ (8 * 11 ^ (a + (b + c))) * ((∏ x ∈ F, x) * 10 ^ cap) := Nat.mul_le_mul_left _ hUnion
      _ = _ := by ac_rfl

#print axioms source_inequalities_of_support

end OMA.Erdos1052Z11SophieSourceBudget
