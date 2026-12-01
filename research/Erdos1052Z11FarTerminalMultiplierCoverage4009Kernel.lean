import Erdos1052Z11FarTerminalMultiplierData4009
import Erdos1052Z11BoundedSubsetProducts
import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11Core45FarSieveData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTerminalMultiplierCoverage4009

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11Core45FarSieveData
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList farNinePrimeList far_nine_prime_tree_valid)
open OMA.Erdos1052Z11FarTerminalMultiplierData4009 (farTerminalMultiplierTree4009 farTerminalMultiplierList4009)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11BoundedSubsetProducts (subsetProductsAtMost subset_prod_mem_of_le)
open private free freeList free_lower from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

private def multiplierCap : ℕ := 174453670886172399589153251066476186022133777
private def prefixFloor : ℕ := 58922351164924629223

/-- All bounded free-core products are reached by the checked subset enumeration. -/
def farTerminalCoreProductCheck4009 (b : ℕ) : Bool :=
  (subsetProductsAtMost (freeList b) multiplierCap).all farTerminalMultiplierTree4009.contains

theorem far_terminal_core_multiplier_mem4009_of_check {b : ℕ} {F : Finset ℕ}
    (hCheck : farTerminalCoreProductCheck4009 b = true) (hb : b ∈ partners) (hF : F ⊆ free b)
    (hProd : (∏ f ∈ F, f) ≤ 174453670886172399589153251066476186022133777) :
    (∏ f ∈ F, f) ∈ farTerminalMultiplierList4009 := by
  have hPos : ∀ f ∈ freeList b, 0 < f := fun f hf =>
    (by decide : 0 < 907039141).trans_le (free_lower b hb f (List.mem_toFinset.mpr hf))
  have hMem : (∏ f ∈ F, f) ∈ subsetProductsAtMost (freeList b) multiplierCap :=
    subset_prod_mem_of_le hPos hF hProd
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hCheck _ hMem)

private theorem mem_take_while_of_sorted {xs : List ℕ} {d hi : ℕ}
    (hOrder : xs.Pairwise (· < ·)) (hd : d ∈ xs) (hHi : d ≤ hi) :
    d ∈ xs.takeWhile (fun x => decide (x ≤ hi)) := by
  induction xs with
  | nil => simp at hd
  | cons x xs ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hOrder
    rcases List.mem_cons.mp hd with rfl | hd
    · rw [List.takeWhile_cons_of_pos (p := fun x => decide (x ≤ hi)) (decide_eq_true hHi)]
      exact List.mem_cons_self ..
    · have hx : x ≤ hi := (hHead d hd).le.trans hHi
      rw [List.takeWhile_cons_of_pos (p := fun x => decide (x ≤ hi)) (decide_eq_true hx)]
      exact List.mem_cons_of_mem _ (ih hTail hd)

/-- Only core factors small enough to multiply the least prefix candidate need checking. -/
def farTerminalPrefixFactors4009 : List ℕ :=
  farTwoFreeMultiplierList.filter fun A => decide (A * prefixFloor ≤ multiplierCap)

/-- The prefix catalog is sorted, so all factors within the quotient cutoff form an initial segment. -/
def farTerminalPrefixProductCheck4009 (A : ℕ) : Bool :=
  (farNinePrimeList.takeWhile fun d => decide (d ≤ multiplierCap / A)).all fun d =>
    farTerminalMultiplierTree4009.contains (A * d)

/-- Check a contiguous block of rows, so that each kernel decision can use bounded memory. -/
def productCheckSlice (rows : List ℕ) (check : ℕ → Bool) (start len : ℕ) : Bool :=
  ((rows.drop start).take len).all check

theorem join_product_check_slices {rows : List ℕ} {check : ℕ → Bool} {i n m : ℕ}
    (hLeft : productCheckSlice rows check i n = true)
    (hRight : productCheckSlice rows check (i + n) m = true) :
    productCheckSlice rows check i (n + m) = true := by
  unfold productCheckSlice at *
  simp only [List.take_add, List.all_append, List.drop_drop, hLeft, hRight, Bool.and_self]

theorem product_checks_of_full_slice {rows : List ℕ} {check : ℕ → Bool} {n : ℕ}
    (hLength : rows.length = n) (hCheck : productCheckSlice rows check 0 n = true) :
    rows.all check = true := by
  simpa only [productCheckSlice, List.drop_zero, ← hLength, List.take_length] using hCheck

theorem far_terminal_prefix_multiplier_mem4009_of_check {A d : ℕ}
    (hChecked : farTerminalPrefixFactors4009.all farTerminalPrefixProductCheck4009 = true)
    (hd : d ∈ farNinePrimeList) (hA : A ∈ farTwoFreeMultiplierList)
    (hProd : A * d ≤ 174453670886172399589153251066476186022133777) :
    A * d ∈ farTerminalMultiplierList4009 := by
  have hPositive : farTwoFreeMultiplierList.all (fun A => decide (0 < A)) = true := by decide +kernel
  have hApos : 0 < A := of_decide_eq_true (List.all_eq_true.mp hPositive A hA)
  have hPrefix := CoreTree.valid_spec far_nine_prime_tree_valid
  have hdFloor : prefixFloor ≤ d := (hPrefix.2.2 d hd).1
  have hFloorCap : A * prefixFloor ≤ multiplierCap := (Nat.mul_le_mul_left A hdFloor).trans hProd
  have hAeligible : A ∈ farTerminalPrefixFactors4009 := List.mem_filter.mpr ⟨hA, decide_eq_true hFloorCap⟩
  have hQuot : d ≤ multiplierCap / A := by
    apply (Nat.le_div_iff_mul_le hApos).mpr
    rw [Nat.mul_comm d A]
    exact hProd
  have hDeligible := mem_take_while_of_sorted hPrefix.2.1 hd hQuot
  have hRow := List.all_eq_true.mp hChecked A hAeligible
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hRow d hDeligible)

/-- The smaller member of a bounded product has square at most the product cutoff. -/
def farTerminalPairFactors4009 : List ℕ :=
  farNinePrimeList.filter fun d => decide (d * d ≤ multiplierCap)

def farTerminalPairPartners4009 (d : ℕ) : List ℕ :=
  (farNinePrimeList.takeWhile fun e => decide (e ≤ multiplierCap / d)).filter
    (fun e => decide (d < e))

def farTerminalPairProductCheck4009 (d : ℕ) : Bool :=
  (farTerminalPairPartners4009 d).all fun e => farTerminalMultiplierTree4009.contains (d * e)

theorem far_terminal_pair_multiplier_mem4009_of_check {d e : ℕ}
    (hChecked : farTerminalPairFactors4009.all farTerminalPairProductCheck4009 = true)
    (hd : d ∈ farNinePrimeList) (he : e ∈ farNinePrimeList) (hLt : d < e)
    (hProd : d * e ≤ 174453670886172399589153251066476186022133777) :
    d * e ∈ farTerminalMultiplierList4009 := by
  have hPrefix := CoreTree.valid_spec far_nine_prime_tree_valid
  have hdPos : 0 < d := (by decide : 0 < 58922351164924629223).trans_le (hPrefix.2.2 d hd).1
  have hSquare : d * d ≤ multiplierCap := (Nat.mul_le_mul_left d hLt.le).trans hProd
  have hDeligible : d ∈ farTerminalPairFactors4009 :=
    List.mem_filter.mpr ⟨hd, decide_eq_true hSquare⟩
  have hQuot : e ≤ multiplierCap / d := by
    apply (Nat.le_div_iff_mul_le hdPos).mpr
    rw [Nat.mul_comm e d]
    exact hProd
  have hePrefix := mem_take_while_of_sorted hPrefix.2.1 he hQuot
  have hEeligible : e ∈ farTerminalPairPartners4009 d :=
    List.mem_filter.mpr ⟨hePrefix, decide_eq_true hLt⟩
  have hRow := List.all_eq_true.mp hChecked d hDeligible
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hRow e hEeligible)

#print axioms far_terminal_core_multiplier_mem4009_of_check
#print axioms far_terminal_prefix_multiplier_mem4009_of_check
#print axioms far_terminal_pair_multiplier_mem4009_of_check

end OMA.Erdos1052Z11FarTerminalMultiplierCoverage4009
