import Erdos1052Z11FarTerminalMultiplierData4018
import Erdos1052Z11BoundedSubsetProducts
import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11Core45FarSieveData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTerminalMultiplierCoverage4018

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11Core45FarSieveData
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList farNinePrimeList far_nine_prime_tree_valid)
open OMA.Erdos1052Z11FarTerminalMultiplierData4018 (farTerminalMultiplierTree4018 farTerminalMultiplierList4018)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11BoundedSubsetProducts (subsetProductsAtMost subset_prod_mem_of_le)
open private free freeList free_lower from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

private def multiplierCap : ℕ := 2506999201691867133929583811123664361881
private def prefixFloor : ℕ := 58922351164924629223

/-- All bounded free-core products are reached by the checked subset enumeration. -/
def farTerminalCoreProductCheck4018 (b : ℕ) : Bool :=
  (subsetProductsAtMost (freeList b) multiplierCap).all farTerminalMultiplierTree4018.contains

theorem far_terminal_core_multiplier_mem4018_of_check {b : ℕ} {F : Finset ℕ}
    (hCheck : farTerminalCoreProductCheck4018 b = true) (hb : b ∈ partners) (hF : F ⊆ free b)
    (hProd : (∏ f ∈ F, f) ≤ 2506999201691867133929583811123664361881) :
    (∏ f ∈ F, f) ∈ farTerminalMultiplierList4018 := by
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
def farTerminalPrefixFactors4018 : List ℕ :=
  farTwoFreeMultiplierList.filter fun A => decide (A * prefixFloor ≤ multiplierCap)

/-- The prefix catalog is sorted, so all factors within the quotient cutoff form an initial segment. -/
def farTerminalPrefixProductCheck4018 (A : ℕ) : Bool :=
  (farNinePrimeList.takeWhile fun d => decide (d ≤ multiplierCap / A)).all fun d =>
    farTerminalMultiplierTree4018.contains (A * d)

def farTerminalPrefixProductSlice4018 (start len : ℕ) : Bool :=
  ((farTerminalPrefixFactors4018.drop start).take len).all farTerminalPrefixProductCheck4018

theorem join_far_terminal_prefix_slices4018 {i n m : ℕ}
    (hLeft : farTerminalPrefixProductSlice4018 i n = true)
    (hRight : farTerminalPrefixProductSlice4018 (i + n) m = true) :
    farTerminalPrefixProductSlice4018 i (n + m) = true := by
  unfold farTerminalPrefixProductSlice4018 at *
  simp only [List.take_add, List.all_append, List.drop_drop, hLeft, hRight, Bool.and_self]

theorem far_terminal_prefix_checks_of_full_slice4018 {n : ℕ}
    (hLength : farTerminalPrefixFactors4018.length = n)
    (hCheck : farTerminalPrefixProductSlice4018 0 n = true) :
    farTerminalPrefixFactors4018.all farTerminalPrefixProductCheck4018 = true := by
  simpa only [farTerminalPrefixProductSlice4018, List.drop_zero, ← hLength, List.take_length] using hCheck

theorem far_terminal_prefix_multiplier_mem4018_of_check {A d : ℕ}
    (hChecked : farTerminalPrefixFactors4018.all farTerminalPrefixProductCheck4018 = true)
    (hd : d ∈ farNinePrimeList) (hA : A ∈ farTwoFreeMultiplierList)
    (hProd : A * d ≤ 2506999201691867133929583811123664361881) :
    A * d ∈ farTerminalMultiplierList4018 := by
  have hPositive : farTwoFreeMultiplierList.all (fun A => decide (0 < A)) = true := by decide +kernel
  have hApos : 0 < A := of_decide_eq_true (List.all_eq_true.mp hPositive A hA)
  have hPrefix := CoreTree.valid_spec far_nine_prime_tree_valid
  have hdFloor : prefixFloor ≤ d := (hPrefix.2.2 d hd).1
  have hFloorCap : A * prefixFloor ≤ multiplierCap := (Nat.mul_le_mul_left A hdFloor).trans hProd
  have hAeligible : A ∈ farTerminalPrefixFactors4018 := List.mem_filter.mpr ⟨hA, decide_eq_true hFloorCap⟩
  have hQuot : d ≤ multiplierCap / A := by
    apply (Nat.le_div_iff_mul_le hApos).mpr
    rw [Nat.mul_comm d A]
    exact hProd
  have hDeligible := mem_take_while_of_sorted hPrefix.2.1 hd hQuot
  have hRow := List.all_eq_true.mp hChecked A hAeligible
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hRow d hDeligible)

#print axioms far_terminal_core_multiplier_mem4018_of_check
#print axioms far_terminal_prefix_multiplier_mem4018_of_check

end OMA.Erdos1052Z11FarTerminalMultiplierCoverage4018
