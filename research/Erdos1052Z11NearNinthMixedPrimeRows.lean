import Erdos1052Z11NearNinthFastShapeChecks
import Erdos1052Z11NearNinthSourceOrderCheck
import Erdos1052Z11NearEightCatalogData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearEightCatalogData
  (nearEightPrimeTree nearEightPrimeList near_eight_prime_tree_valid)
open OMA.Erdos1052Z11NearNinthFastShapeChecks (checkRankNineShapeCandidates)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open private mixedFactors mixed_factor_in_list from Erdos1052Z11NearNinthSourceOrderCheck

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

/-- For each free factor, the number of earlier entries that can fit the cutoff. -/
def mixedFactorPrefixes : List (ℕ × ℕ) :=
  [(907039141, 589), (2147477503, 530), (2147483647, 530), (2618044087, 511),
    (3429742051, 497), (16240345087, 390), (27437936767, 364), (165030587263, 281),
    (1965081755647, 197), (2078764168447, 197), (237406436816383, 78),
    (599713149831883, 62), (28770761984442367, 20), (57541523965341613, 14),
    (57541523968855453, 14)]

private theorem mixed_prefixes_cover : mixedFactorPrefixes.map Prod.fst = mixedFactors := by
  decide +kernel

theorem mixed_factor_prefix_mem {b c f : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hf : f ∈ availableFactors b c) (hfHi : f ≤ b) :
    ∃ count, (f, count) ∈ mixedFactorPrefixes := by
  have hFactor := mixed_factor_in_list hb hc hf hfHi
  rw [← mixed_prefixes_cover] at hFactor
  obtain ⟨⟨g, count⟩, hRow, rfl⟩ := List.mem_map.mp hFactor
  exact ⟨count, hRow⟩

private def validPrefix (entry : ℕ × ℕ) : Bool :=
  match nearEightPrimeTree.atIndex entry.2 with
  | none => false
  | some d => decide (5 * 10 ^ 37 + 15 < 2 * (d * entry.1))

private theorem mixed_prefix_cutoffs_checked : mixedFactorPrefixes.all validPrefix = true := by
  decide +kernel

/-- Check the possible successors for one indexed earlier prime and free factor. -/
def mixedRowCheck (f i : ℕ) : Bool :=
  match nearEightPrimeTree.atIndex i with
  | none => false
  | some d => checkRankNineShapeCandidates 8 (d * f)

/-- Check the indicated consecutive earlier entries for a fixed free factor. -/
def mixedBlockCheck (f start count : ℕ) : Bool :=
  (List.range' start count).all (mixedRowCheck f)

theorem mixed_block_check_append {f start left right : ℕ}
    (hLeft : mixedBlockCheck f start left = true)
    (hRight : mixedBlockCheck f (start + left) right = true) :
    mixedBlockCheck f start (left + right) = true := by
  unfold mixedBlockCheck at hLeft hRight ⊢
  rw [← List.range'_append_1, List.all_append, hLeft, hRight]
  rfl

theorem mixed_row_check_of_factor {d f count : ℕ} (hd : d ∈ nearEightPrimeList)
    (hPrefix : (f, count) ∈ mixedFactorPrefixes) (hFit : 2 * (d * f) ≤ 5 * 10 ^ 37 + 15)
    (hCheck : mixedBlockCheck f 0 count = true) : checkRankNineShapeCandidates 8 (d * f) = true := by
  obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hd
  have hil : i < count := by
    by_contra! hBefore
    have hn : count < nearEightPrimeList.length := hBefore.trans_lt hi
    have hBoundary := List.all_eq_true.mp mixed_prefix_cutoffs_checked (f, count) hPrefix
    unfold validPrefix at hBoundary
    rw [CoreTree.at_index_eq_get near_eight_prime_tree_valid] at hBoundary
    change (match nearEightPrimeList[count]? with
      | none => false
      | some e => decide (5 * 10 ^ 37 + 15 < 2 * (e * f))) = true at hBoundary
    rw [List.getElem?_eq_getElem hn] at hBoundary
    have hBoundaryLt : 5 * 10 ^ 37 + 15 < 2 * (nearEightPrimeList[count] * f) :=
      of_decide_eq_true hBoundary
    have hSorted : nearEightPrimeList.Pairwise (· < ·) :=
      (CoreTree.valid_spec near_eight_prime_tree_valid).2.1
    have hdGe : nearEightPrimeList[count] ≤ d := by
      rw [← hAt]
      rcases Nat.lt_or_eq_of_le hBefore with hlt | heq
      · exact (List.pairwise_iff_getElem.mp hSorted count i hn hi hlt).le
      · subst count
        exact Nat.le_refl _
    have hD := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right f hdGe)
    exact (Nat.not_le_of_lt hBoundaryLt) (hD.trans hFit)
  have hiRange : i ∈ List.range' 0 count := List.mem_range'_1.mpr ⟨Nat.zero_le i, by simpa only [Nat.zero_add] using hil⟩
  have hRow := List.all_eq_true.mp hCheck i hiRange
  have hKey : nearEightPrimeTree.atIndex i = some d := by
    rw [CoreTree.at_index_eq_get near_eight_prime_tree_valid]
    change nearEightPrimeList[i]? = some d
    rw [List.getElem?_eq_getElem hi, hAt]
  simpa only [mixedRowCheck, hKey] using hRow

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
