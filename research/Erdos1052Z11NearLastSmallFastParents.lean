import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallFastParents

open OMA.Erdos1052Z11NearLastSmallCoreMultipliers (lastSmallSuccessorCap)
open OMA.Erdos1052Z11NearLastSmallParentProducts (exteriorFloor nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallLowPowersSupport (checkLowParent checkLowMultiplier)
open private parentsUpTo parents_sorted from Erdos1052Z11NearLastSmallParentProducts

/-- Enumerate pairs only up to the product cutoff in each sorted tail. -/
private def boundedPairs (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | p :: ps =>
    ((ps.takeWhile (fun q => decide (m * (p * q) ≤ lastSmallSuccessorCap))).map (p * ·)) ++
      boundedPairs m ps

private theorem mem_bounded_tail {m p q : ℕ} {ps : List ℕ}
    (hSort : ps.Pairwise (· < ·)) (hq : q ∈ ps) (hCap : m * (p * q) ≤ lastSmallSuccessorCap) :
    q ∈ ps.takeWhile (fun r => decide (m * (p * r) ≤ lastSmallSuccessorCap)) := by
  induction ps with
  | nil => simp at hq
  | cons r rs ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [List.takeWhile, hCap]
    · have hSorted := List.pairwise_cons.mp hSort
      have hSmall := (Nat.mul_le_mul_left m (Nat.mul_le_mul_left p (hSorted.1 q hq).le)).trans hCap
      simp only [List.takeWhile, decide_eq_true hSmall]
      exact List.mem_cons_of_mem r (ih hSorted.2 hq)

private theorem mem_bounded_pairs {m p q : ℕ} {ps : List ℕ}
    (hSort : ps.Pairwise (· < ·)) (hp : p ∈ ps) (hq : q ∈ ps) (hpq : p < q)
    (hCap : m * (p * q) ≤ lastSmallSuccessorCap) : p * q ∈ boundedPairs m ps := by
  induction ps with
  | nil => simp at hp
  | cons r rs ih =>
    have hSorted := List.pairwise_cons.mp hSort
    have hHeadOrTail := List.mem_cons.mp hp
    rw [boundedPairs, List.mem_append]
    rcases hHeadOrTail with rfl | hp
    · have hqTail := (List.mem_cons.mp hq).resolve_left hpq.ne.symm
      exact Or.inl (List.mem_map.mpr ⟨q,mem_bounded_tail hSorted.2 hqTail hCap,rfl⟩)
    · have hqTail := (List.mem_cons.mp hq).resolve_left
        (ne_of_gt ((hSorted.1 p hp).trans hpq))
      exact Or.inr (ih hSorted.2 hp hqTail)

def nearLastSmallFastParents (m : ℕ) : List ℕ :=
  [1] ++ parentsUpTo (lastSmallSuccessorCap / m) ++
    boundedPairs m (parentsUpTo (lastSmallSuccessorCap / (m * exteriorFloor)))

private theorem original_parent_mem_fast {m d : ℕ} (h : d ∈ nearLastSmallParentProducts m) :
    d ∈ nearLastSmallFastParents m := by
  rw [nearLastSmallParentProducts, List.mem_append] at h
  rw [nearLastSmallFastParents, List.mem_append]
  refine h.imp_right ?_
  intro hPair
  obtain ⟨hd, hCap⟩ := List.mem_filter.mp hPair
  obtain ⟨ds, hDs, rfl⟩ := List.mem_map.mp hd
  let ps := parentsUpTo (lastSmallSuccessorCap / (m * exteriorFloor))
  obtain ⟨hSub,hLen⟩ := List.mem_sublistsLen.mp hDs
  have hPs : ps.Pairwise (· < ·) := parents_sorted.sublist (List.takeWhile_sublist _)
  match ds with
  | [p, q] =>
    have hOrd := (List.pairwise_cons.mp (hPs.sublist hSub)).1 q (List.mem_cons_self ..)
    change p * (q * 1) ∈ boundedPairs m ps
    rw [mul_one]
    have hP : p ∈ ps := hSub.subset (List.mem_cons_self ..)
    have hQ : q ∈ ps := hSub.subset (List.mem_cons_of_mem p (List.mem_cons_self ..))
    apply mem_bounded_pairs hPs hP hQ hOrd
    simpa only [List.prod_cons, List.prod_nil, mul_one] using of_decide_eq_true hCap
  | [] | [_] | _ :: _ :: _ :: _ => simp at hLen

theorem check_low_multiplier_of_fast_parents {m : ℕ}
    (h : (nearLastSmallFastParents m).all (checkLowParent m) = true) :
    checkLowMultiplier m = true := by
  apply List.all_eq_true.mpr
  intro d hd
  exact List.all_eq_true.mp h d (original_parent_mem_fast hd)

#print axioms check_low_multiplier_of_fast_parents

end OMA.Erdos1052Z11NearLastSmallFastParents
