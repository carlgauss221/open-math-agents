import Erdos1052Z11FarSeedProductOrderThrough1726
import Erdos1052Z11NearNineCatalogData
import Erdos1052Z11NearSmallBinaryOneExteriorArithmetic

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

open OMA.Erdos1052Z11FarSeedProductOrderThrough1726 (farSeedProductListCheck)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree)
open OMA.Erdos1052Z11NearSmallBinaryOneExteriorChecks (nearSmallBinaryTwoFreeMultipliers)

private theorem multipliers_increasing : nearSmallBinaryTwoFreeMultipliers.Pairwise (· < ·) := by
  decide +kernel

private theorem mem_bounded_multiplier {ms : List ℕ} {d M : ℕ}
    (hSorted : ms.Pairwise (· < ·)) (hMem : M ∈ ms) (hProd : 2 * (d * M) ≤ 10 ^ 45) :
    M ∈ ms.takeWhile (fun m => decide (2 * (d * m) ≤ 10 ^ 45)) := by
  induction ms with
  | nil => simp at hMem
  | cons m ms ih =>
    obtain ⟨hHeadLt, hTailSorted⟩ := List.pairwise_cons.mp hSorted
    have hHeadLe : m ≤ M := by
      rcases List.mem_cons.mp hMem with rfl | hm
      · rfl
      · exact (hHeadLt _ hm).le
    have hHeadFits : 2 * (d * m) ≤ 10 ^ 45 :=
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d hHeadLe)).trans hProd
    rw [List.takeWhile_cons_of_pos (p := fun m => decide (2 * (d * m) ≤ 10 ^ 45))
      (decide_eq_true hHeadFits)]
    rw [List.mem_cons] at hMem ⊢
    exact hMem.imp id (ih hTailSorted)

/-- The sorted multiplier list can stop at the first product exceeding the bound. -/
def nearOneSeedProducts (d : ℕ) : List ℕ :=
  (nearSmallBinaryTwoFreeMultipliers.takeWhile fun M => decide (2 * (d * M) ≤ 10 ^ 45)).map (d * ·)

theorem near_one_seed_product_mem {d M : ℕ} (hM : M ∈ nearSmallBinaryTwoFreeMultipliers)
    (hProd : 2 * (d * M) ≤ 10 ^ 45) : d * M ∈ nearOneSeedProducts d :=
  List.mem_map.mpr ⟨M, mem_bounded_multiplier multipliers_increasing hM hProd, rfl⟩

/-- Check the permitted products associated with a consecutive range of catalog indices. -/
def nearOneSeedRangeCheck (start count : ℕ) : Bool :=
  (List.range' start count).all fun i =>
    farSeedProductListCheck (nearOneSeedProducts ((nearNinePrimeTree.atIndex i).getD 0))

theorem near_one_seed_range_check_append {start n m : ℕ}
    (hFirst : nearOneSeedRangeCheck start n = true)
    (hSecond : nearOneSeedRangeCheck (start + n) m = true) :
    nearOneSeedRangeCheck start (n + m) = true := by
  unfold nearOneSeedRangeCheck at *
  rw [← List.range'_append_1, List.all_append, hFirst, hSecond]
  rfl

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
