import Erdos1052Z11FarHeavySmallSeedAt2446Data
import Erdos1052Z11FarSmallBinaryOneExteriorSupport

namespace OMA.Erdos1052Z11FarHeavySmallSeedAt2446

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 6000

private def rawHeavyCofactors : List ℕ :=
  ((List.range 19).flatMap fun j => farTwoFreeMultiplierList.map (11 ^ j * ·)).filter
    (fun c => decide (c ≤ (10 ^ 45 + 1) / 2 ^ 84))

private theorem supported_cofactors_checked :
    rawHeavyCofactors.all heavyCofactors.contains = true := by
  decide +kernel

private theorem heavy_cofactors_increasing : heavyCofactors.Pairwise (· < ·) := by
  decide +kernel

theorem heavy_cofactor_mem {j A : ℕ} (hj : j ≤ 18) (hA : A ∈ farTwoFreeMultiplierList)
    (hBound : 11 ^ j * A ≤ (10 ^ 45 + 1) / 2 ^ 84) :
    11 ^ j * A ∈ heavyCofactors := by
  have hRaw : 11 ^ j * A ∈ rawHeavyCofactors :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨A, hA, rfl⟩⟩, decide_eq_true hBound⟩
  exact List.contains_iff_mem.mp (List.all_eq_true.mp supported_cofactors_checked _ hRaw)

def heavySmallValue (q c : ℕ) : ℕ := 2 * q * c - 1

/-- Larger cofactors can be skipped once the supplier exceeds its size bound. -/
def possibleSupplierCofactors (q : ℕ) : List ℕ :=
  heavyCofactors.takeWhile fun c => decide (heavySmallValue q c ≤ 10 ^ 45)

private theorem mem_bounded_supplier {xs : List ℕ} {q c : ℕ}
    (hSorted : xs.Pairwise (· < ·)) (hMem : c ∈ xs) (hBound : heavySmallValue q c ≤ 10 ^ 45) :
    c ∈ xs.takeWhile (fun d => decide (heavySmallValue q d ≤ 10 ^ 45)) := by
  induction xs with
  | nil => simp at hMem
  | cons d xs ih =>
    obtain ⟨hHeadLt, hSortedTail⟩ := List.pairwise_cons.mp hSorted
    have hHeadLe : d ≤ c := by
      rcases List.mem_cons.mp hMem with rfl | hd
      · rfl
      · exact (hHeadLt _ hd).le
    have hHeadFits : heavySmallValue q d ≤ 10 ^ 45 :=
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left (2 * q) hHeadLe) 1).trans hBound
    rw [List.takeWhile_cons_of_pos (p := fun c => decide (heavySmallValue q c ≤ 10 ^ 45))
      (decide_eq_true hHeadFits)]
    rw [List.mem_cons] at hMem ⊢
    exact hMem.imp id (ih hSortedTail)

theorem supplier_cofactor_mem {q c : ℕ} (hc : c ∈ heavyCofactors)
    (hBound : heavySmallValue q c ≤ 10 ^ 45) : c ∈ possibleSupplierCofactors q :=
  mem_bounded_supplier heavy_cofactors_increasing hc hBound

def farHeavySeedCheck (x : ℕ) : Bool :=
  if x % 3 = 1 then
    farHeavySmallSeedIndices.all fun row =>
      if (x - 1) % (4 * row.2) = 0 then decide ((row.1 ^ (2 * row.2) + 1) % x ≠ 0)
      else true
  else true

def heavyCheckAt (a : ℕ) : Bool :=
  heavyCofactors.all fun B =>
    let q := 2 ^ a * B - 1
    if q ≤ 10 ^ 45 ∧ q % 3 = 1 then
      (possibleSupplierCofactors q).all (fun c => farHeavySeedCheck (heavySmallValue q c))
    else true

def heavyCheckRange (start count : ℕ) : Bool :=
  (List.range' start count).all heavyCheckAt

theorem heavy_check_range_append {start n m : ℕ}
    (hFirst : heavyCheckRange start n = true)
    (hSecond : heavyCheckRange (start + n) m = true) : heavyCheckRange start (n + m) = true := by
  unfold heavyCheckRange at *
  rw [← List.range'_append_1, List.all_append, hFirst, hSecond]
  rfl

end OMA.Erdos1052Z11FarHeavySmallSeedAt2446
