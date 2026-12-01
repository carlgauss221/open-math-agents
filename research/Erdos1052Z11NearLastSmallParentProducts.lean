import Erdos1052Z11NearLastSmallCoreMultipliers
import Erdos1052Z11NearNineCatalogData

namespace OMA.Erdos1052Z11NearLastSmallParentProducts

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearNineCatalogData
  (nearNinePrimeList near_nine_prime_tree_valid)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers (lastSmallSuccessorCap)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def exteriorFloor : ℕ := 25364273089539473407

private def closeParentList : List ℕ := [25364273089539473407,40509232342592651263]

def lastSmallParentList : List ℕ := closeParentList ++ nearNinePrimeList

theorem near_last_parent_mem {p : ℕ} (hp : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) :
    p ∈ lastSmallParentList := by
  rcases hp with hc | hz
  · have hEq : closeParentList.toFinset = closePrimes := by decide +kernel
    exact List.mem_append_left _ (List.mem_toFinset.mp (hEq.symm ▸ hc))
  · exact List.mem_append_right _ hz

private theorem parent_floor {p : ℕ} (hp : p ∈ lastSmallParentList) : exteriorFloor ≤ p := by
  rcases List.mem_append.mp hp with hc | hn
  · exact (by decide +kernel : ∀ p ∈ closeParentList, exteriorFloor ≤ p) p hc
  · exact (by decide : exteriorFloor ≤ 58922351164924629223).trans
      ((CoreTree.valid_spec near_nine_prime_tree_valid).2.2 p hn).1

private theorem parents_sorted : lastSmallParentList.Pairwise (· < ·) := by
  apply List.pairwise_append.mpr
  refine ⟨by decide +kernel, (CoreTree.valid_spec near_nine_prime_tree_valid).2.1, ?_⟩
  intro x hx y hy
  have hxHi := (by decide +kernel : ∀ x ∈ closeParentList, x < 58922351164924629223) x hx
  exact hxHi.trans_le ((CoreTree.valid_spec near_nine_prime_tree_valid).2.2 y hy).1

private def parentsUpTo (cap : ℕ) : List ℕ :=
  lastSmallParentList.takeWhile (fun p => decide (p ≤ cap))

private theorem take_while_mem_of_sorted {d cap : ℕ} {ps : List ℕ}
    (hSort : ps.Pairwise (· < ·)) (hd : d ∈ ps) (hCap : d ≤ cap) :
    d ∈ ps.takeWhile (fun p => decide (p ≤ cap)) := by
  induction ps with
  | nil => simp at hd
  | cons p ps ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSort
    rcases List.mem_cons.mp hd with rfl | hMem
    · simp [List.takeWhile, hCap]
    · have hpCap : p ≤ cap := (hHead d hMem).le.trans hCap
      simp only [List.takeWhile, decide_eq_true hpCap]
      exact List.mem_cons_of_mem p (ih hTail hMem)

private theorem mem_parents_up_to {d cap : ℕ} (hd : d ∈ lastSmallParentList) (hCap : d ≤ cap) :
    d ∈ parentsUpTo cap :=
  take_while_mem_of_sorted parents_sorted hd hCap

/-- One, one earlier exterior, or two distinct earlier exteriors, within
the size available to the last small successor. -/
def nearLastSmallParentProducts (m : ℕ) : List ℕ :=
  [1] ++ parentsUpTo (lastSmallSuccessorCap / m) ++
    (((List.sublistsLen 2 (parentsUpTo (lastSmallSuccessorCap / (m * exteriorFloor)))).map
      List.prod).filter (fun d => decide (m * d ≤ lastSmallSuccessorCap)))

theorem near_last_small_parent_product_mem {m : ℕ} {H : Finset ℕ}
    (hm : 0 < m) (hH : ∀ d ∈ H, d ∈ lastSmallParentList) (hCount : H.card ≤ 2)
    (hCap : m * (∏ d ∈ H, d) ≤ lastSmallSuccessorCap) :
    (∏ d ∈ H, d) ∈ nearLastSmallParentProducts m := by
  have hCases : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 := by omega
  rcases hCases with hEmpty | hOne | hTwo
  · rw [Finset.card_eq_zero.mp hEmpty, Finset.prod_empty]
    simp [nearLastSmallParentProducts]
  · obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hOne
    rw [Finset.prod_singleton] at hCap ⊢
    have hD : d ≤ lastSmallSuccessorCap / m :=
      (Nat.le_div_iff_mul_le hm).mpr (by simpa [mul_comm] using hCap)
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
      (mem_parents_up_to (hH d (Finset.mem_singleton_self _)) hD))))
  · let candidates := parentsUpTo (lastSmallSuccessorCap / (m * exteriorFloor))
    have hCandidates (d : ℕ) (hd : d ∈ H) : d ∈ candidates := by
      let V := H.erase d
      have hV : V.card = 1 := by
        change (H.erase d).card = 1
        rw [Finset.card_erase_of_mem hd, hTwo]
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hV
      have heV : e ∈ V := he.symm ▸ Finset.mem_singleton_self e
      change e ∈ H.erase d at heV
      have heH : e ∈ H := Finset.mem_of_mem_erase heV
      have hProd : (∏ f ∈ H, f) = d * e := by
        rw [← Finset.mul_prod_erase H (fun x => x) hd]
        change d * (∏ f ∈ V, f) = d * e
        rw [he, Finset.prod_singleton]
      have hLo := parent_floor (hH e heH)
      have hPositive : 0 < m * exteriorFloor := Nat.mul_pos hm (by decide)
      have hD : d ≤ lastSmallSuccessorCap / (m * exteriorFloor) := by
        apply (Nat.le_div_iff_mul_le hPositive).mpr
        calc
          d * (m * exteriorFloor) = m * d * exteriorFloor := by ac_rfl
          _ ≤ m * d * e := Nat.mul_le_mul_left _ hLo
          _ = m * (∏ f ∈ H, f) := by rw [hProd, mul_assoc]
          _ ≤ lastSmallSuccessorCap := hCap
      exact mem_parents_up_to (hH d hd) hD
    have hSub : H.val ≤ (candidates : Multiset ℕ) :=
      Finset.val_le_iff_val_subset.mpr (fun d hd => Multiset.mem_coe.mpr (hCandidates d (Finset.mem_val.mp hd)))
    have hSet : H.val ∈ Multiset.powersetCard 2 (candidates : Multiset ℕ) :=
      Multiset.mem_powersetCard.mpr ⟨hSub,hTwo⟩
    rw [Multiset.powersetCard_coe] at hSet
    obtain ⟨ds,hDs,hEq⟩ := List.mem_map.mp (Multiset.mem_coe.mp hSet)
    have hProduct : ds.prod = ∏ d ∈ H, d := by
      rw [← Multiset.prod_coe, hEq]
      exact Finset.prod_val H
    apply List.mem_append.mpr
    right
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ds,hDs,hProduct⟩,decide_eq_true hCap⟩

#print axioms near_last_parent_mem
#print axioms near_last_small_parent_product_mem

end OMA.Erdos1052Z11NearLastSmallParentProducts
