import Erdos1052Z11SophieSourceBudget
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace OMA.Erdos1052Z11SophieSourceBudget

open scoped BigOperators

set_option exponentiation.threshold 1000

def smallBinarySupport (T : Finset ℕ) := T.filter (fun p => p ≤ 10 ^ 45)

def largeBinarySupport (T : Finset ℕ) := T.filter (fun p => 10 ^ 45 < p)

private theorem product_split (T : Finset ℕ) :
    (∏ p ∈ T, p) = (∏ p ∈ largeBinarySupport T, p) * ∏ p ∈ smallBinarySupport T, p := by
  simpa only [smallBinarySupport, largeBinarySupport, not_lt, id_eq] using
    (Finset.prod_filter_mul_prod_filter_not T (fun p : ℕ => 10 ^ 45 < p) id).symm

private theorem large_nonempty {T : Finset ℕ} (hSmall : (smallBinarySupport T).card ≤ 14)
    (hProduct : 10 ^ 799 < ∏ p ∈ T, p) : (largeBinarySupport T).Nonempty := by
  by_contra! h
  have hBound : (∏ p ∈ smallBinarySupport T, p) ≤ (10 : ℕ) ^ (45 * 14) := calc
    _ ≤ (10 ^ 45) ^ (smallBinarySupport T).card := Finset.prod_le_pow_card _ _ _ fun p hp =>
      (Finset.mem_filter.mp hp).2
    _ = (10 : ℕ) ^ (45 * (smallBinarySupport T).card) := (Nat.pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hSmall)
  rw [product_split, h, Finset.prod_empty, Nat.one_mul] at hProduct
  exact hProduct.not_ge (hBound.trans (by decide +kernel))

private theorem split_one_and_two {A D : Finset ℕ} {l : ℕ}
    (hAD : Disjoint A D) (hA1 : (largeBinarySupport A).card = 1) (hD2 : (largeBinarySupport D).card = 2)
    (hPrime : ∀ p ∈ A ∪ D, p.Prime)
    (hFloor : ∀ p ∈ A ∪ D, exteriorFloor ≤ p)
    (hAComp : ¬ (∏ p ∈ A, p).Prime) (hSmall : (smallBinarySupport (A ∪ D)).card = l) :
    ∃ p ∈ largeBinarySupport A, ∃ q ∈ largeBinarySupport D, ∃ u ∈ largeBinarySupport D, ∃ i s t : ℕ,
      q ≠ u ∧ 1 ≤ i ∧ i ≤ l ∧ 0 < s ∧ s ≤ 10 ^ (45 * i) ∧
      exteriorFloor ^ (l-i) ≤ t ∧ t ≤ 10 ^ (45 * (l-i)) ∧ (l-i = 0 → t = 1) ∧
      (∏ x ∈ A, x) = p * s ∧ (∏ x ∈ D, x) = q * u * t ∧
      (∏ x ∈ smallBinarySupport (A ∪ D), x) = s * t := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hA1
  obtain ⟨q, u, hNe, hPair⟩ := Finset.card_eq_two.mp hD2
  have hpLarge : p ∈ largeBinarySupport A := hp ▸ Finset.mem_singleton_self p
  have hqLarge : q ∈ largeBinarySupport D := hPair ▸ Finset.mem_insert_self _ _
  have huLarge : u ∈ largeBinarySupport D := hPair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
  let i := (smallBinarySupport A).card
  let s := ∏ x ∈ smallBinarySupport A, x
  let t := ∏ x ∈ smallBinarySupport D, x
  have hA : (∏ x ∈ A, x) = p * s := by rw [product_split, hp, Finset.prod_singleton]
  have hD : (∏ x ∈ D, x) = q * u * t := by rw [product_split, hPair, Finset.prod_pair hNe]
  have hi : 1 ≤ i := by
    by_contra! h
    have hEmpty := Finset.card_eq_zero.mp (show (smallBinarySupport A).card = 0 by omega)
    have hProd : (∏ x ∈ A, x) = p := by simpa only [s, hEmpty, Finset.prod_empty, Nat.mul_one] using hA
    exact hAComp (hProd ▸ hPrime p (Finset.mem_union_left _ (Finset.mem_filter.mp hpLarge).1))
  have hSmallDisj : Disjoint (smallBinarySupport A) (smallBinarySupport D) :=
    hAD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hCover : smallBinarySupport (A ∪ D) = smallBinarySupport A ∪ smallBinarySupport D := Finset.filter_union _ _ _
  have hCard : l = i + (smallBinarySupport D).card := by
    rw [← hSmall, hCover, Finset.card_union_of_disjoint hSmallDisj]
  have htCard : (smallBinarySupport D).card = l - i := by omega
  have ht : exteriorFloor ^ (l - i) ≤ t := by
    rw [← htCard, ← Finset.prod_const (s := smallBinarySupport D)]
    exact Finset.prod_le_prod' fun x hx => hFloor x
      (Finset.mem_union_right _ (Finset.mem_filter.mp hx).1)
  have htCap : t ≤ 10 ^ (45 * (l - i)) := by
    rw [← htCard, Nat.pow_mul]
    exact Finset.prod_le_pow_card _ _ _ fun x hx => (Finset.mem_filter.mp hx).2
  have htEmpty (h : l - i = 0) : t = 1 := by
    simp only [t, Finset.card_eq_zero.mp (htCard.trans h), Finset.prod_empty]
  have hs : 0 < s := Finset.prod_pos fun x hx => (hPrime x
    (Finset.mem_union_left _ (Finset.mem_filter.mp hx).1)).pos
  have hsCap : s ≤ 10 ^ (45 * i) := by
    rw [Nat.pow_mul]
    exact Finset.prod_le_pow_card _ _ _ fun x hx => (Finset.mem_filter.mp hx).2
  refine ⟨p, hpLarge, q, hqLarge, u, huLarge, i, s, t, hNe, hi, by omega, hs, hsCap,
    ht, htCap, htEmpty, hA, hD, ?_⟩
  rw [hCover, Finset.prod_union hSmallDisj]

/-- When both Sophie factors are composite and have three large prime
divisors in total, one contains one large prime and the other contains two.
The remaining factors split the small binary support. -/
theorem split_three_large_binary_primes {U V : Finset ℕ} {l : ℕ}
    (hDisj : Disjoint U V) (hPrime : ∀ p ∈ U ∪ V, p.Prime)
    (hFloor : ∀ p ∈ U ∪ V, exteriorFloor ≤ p)
    (hSmall : (smallBinarySupport (U ∪ V)).card = l) (hl : l ≤ 14) (hLarge : (largeBinarySupport (U ∪ V)).card = 3)
    (hUP : 10 ^ 799 < ∏ p ∈ U, p) (hVP : 10 ^ 799 < ∏ p ∈ V, p)
    (hUC : ¬ (∏ p ∈ U, p).Prime) (hVC : ¬ (∏ p ∈ V, p).Prime) :
    ∃ swap : Bool,
      let A := if swap then V else U
      let D := if swap then U else V
      ∃ p ∈ largeBinarySupport A, ∃ q ∈ largeBinarySupport D, ∃ u ∈ largeBinarySupport D, ∃ i s t : ℕ,
        q ≠ u ∧ 1 ≤ i ∧ i ≤ l ∧ 0 < s ∧ s ≤ 10 ^ (45 * i) ∧
        exteriorFloor ^ (l-i) ≤ t ∧ t ≤ 10 ^ (45 * (l-i)) ∧ (l-i = 0 → t = 1) ∧
        (∏ x ∈ A, x) = p * s ∧ (∏ x ∈ D, x) = q * u * t ∧
        (∏ x ∈ smallBinarySupport (U ∪ V), x) = s * t := by
  have hUle : (smallBinarySupport U).card ≤ l := by
    rw [← hSmall]
    exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
  have hVle : (smallBinarySupport V).card ≤ l := by
    rw [← hSmall]
    exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right)
  have hUpos := Finset.card_pos.mpr (large_nonempty (hUle.trans hl) hUP)
  have hVpos := Finset.card_pos.mpr (large_nonempty (hVle.trans hl) hVP)
  have hLargeDisj : Disjoint (largeBinarySupport U) (largeBinarySupport V) :=
    hDisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hLargeCover : largeBinarySupport (U ∪ V) = largeBinarySupport U ∪ largeBinarySupport V := Finset.filter_union _ _ _
  have hSum : (largeBinarySupport U).card + (largeBinarySupport V).card = 3 := by
    rw [← Finset.card_union_of_disjoint hLargeDisj, ← hLargeCover]
    exact hLarge
  by_cases h : (largeBinarySupport U).card = 1
  · have hV : (largeBinarySupport V).card = 2 := by omega
    exact ⟨false, split_one_and_two hDisj h hV hPrime hFloor hUC hSmall⟩
  · refine ⟨true, ?_⟩
    have hV : (largeBinarySupport V).card = 1 := by omega
    have hU : (largeBinarySupport U).card = 2 := by omega
    have := split_one_and_two hDisj.symm hV hU
      (fun p hp => hPrime p (Finset.union_comm V U ▸ hp))
      (fun p hp => hFloor p (Finset.union_comm V U ▸ hp)) hVC
      (Finset.union_comm U V ▸ hSmall)
    simpa only [if_true, Finset.union_comm V U] using this

#print axioms split_three_large_binary_primes

end OMA.Erdos1052Z11SophieSourceBudget
