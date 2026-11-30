import Erdos1052Z11NearSixteenEleventhWindow
import Erdos1052Z11NearSquareEarlyTraversal
import Erdos1052Z11NearSquareLateTraversal
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTenthPrefixTraversal

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearFourteenNinthCut (NearFourteenEightCatalogs)
open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareHeads squareHead_mem squareFourthChoices squareFourth_mem
    squareFifthChoices squareFifth_mem squareSixthChoices squareSixth_mem)
open OMA.Erdos1052Z11NearSquareLateTraversal (squareSeventhChoices squareSeventh_mem)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (beforeEighthTable before_eighth_of_catalogs)
open OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog (WTree w_tree_valid)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (coreTreeWindow rawGcdSourceWindow)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCoreCandidates (nearExactTwelveSixthHighCoreCandidates)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases (nearExactTenSixthCoreCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthSourceCandidates (nearExactTwelveSixthSourceCandidates)
open OMA.Erdos1052Z11NearEightCandidates (nearEightCoreList nearEightCoreCandidates)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreList nearFifthHighCoreCandidates)
open OMA.Erdos1052Z11NearExactTenSixthCoreCandidates
  (nearExactTenSixthHighCoreList nearExactTenSixthHighCoreCandidates)
open private highCoreList from Erdos1052Z11NearExactTwelveSixthCoreCandidates
open private gcdWindowCandidate from Erdos1052Z11NearExactTenSeedRawSourceWindow
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private mem_core_tree_window from Erdos1052Z11NearExactTenSeedCoreIndex
open private remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

/-- The full eighth window at the effective count cutoff. -/
def nearTenthEighthChoices (b c v : ℕ) (R : ℕ × ℕ) : List ℕ :=
  let hi := min (remainingCountCutoff 4 R - 1) (201 * 10 ^ 29 - 1)
  coreTreeWindow (WTree b c) (max v (lowerThreshold R)) hi

theorem near_tenth_eighth_mem {b c p q r s t u v w : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (h : NearFourteenEightCatalogs b c p q r s t u v w) :
    w ∈ nearTenthEighthChoices b c v (nearPrefixProducts b c [p,q,r,s,t,u,v]) := by
  have hHi := h.eighthCut.trans_le (remaining_count_cutoff_mono (k := 4) h.seventhThreshold)
  unfold nearTenthEighthChoices
  exact mem_core_tree_window (w_tree_valid hb hc) h.eighth h.eighthLower
    (le_min (Nat.le_sub_one_of_lt h.eighthCut) (Nat.le_sub_one_of_lt (hHi.trans (by decide))))

/-- A test of the full list of earlier primes, the products through the seventh, and the eighth prime. -/
abbrev NearTenthLeaf := (ℕ × ℕ) → List ℕ → ℕ → Bool

def nearTenthAtSeventh (test : NearTenthLeaf) (b c v : ℕ) (prior : List ℕ) (R6 : ℕ × ℕ) : Bool :=
  let R7 := extendProducts R6 v
  if lowerThreshold R7 ≤ 5 * 10 ^ 30 then
    (nearTenthEighthChoices b c v R7).all (test R7 (prior ++ [v]))
  else true

def nearTenthAtSixth (test : NearTenthLeaf) (b c u : ℕ) (prior : List ℕ) (R6 : ℕ × ℕ) : Bool :=
  if lowerThreshold R6 ≤ 17 * 10 ^ 28 then
    (squareSeventhChoices b c u prior R6).all (fun v => nearTenthAtSeventh test b c v prior R6)
  else true

def nearTenthAtFifth (test : NearTenthLeaf) (b c p q r s t : ℕ) (R5 : ℕ × ℕ) : Bool :=
  (squareSixthChoices b c p q r s t R5).all fun u =>
    nearTenthAtSixth test b c u [p,q,r,s,t,u] (extendProducts R5 u)

def nearTenthAtFourth (test : NearTenthLeaf) (b c p q r s : ℕ) (R4 : ℕ × ℕ) : Bool :=
  (squareFifthChoices b c p q r s R4).all fun t =>
    nearTenthAtFifth test b c p q r s t (extendProducts R4 t)

def nearTenthHeadFourthCheck (test : NearTenthLeaf) (b c : ℕ) (head : ℕ × ℕ × ℕ) (s : ℕ) : Bool :=
  let (p,q,r) := head
  nearTenthAtFourth test b c p q r s (nearPrefixProducts b c [p,q,r,s])

def nearTenthHeadCheck (test : NearTenthLeaf) (b c : ℕ) (head : ℕ × ℕ × ℕ) : Bool :=
  let (p,q,r) := head
  (squareFourthChoices b c p q r (nearPrefixProducts b c [p,q,r])).all
    (nearTenthHeadFourthCheck test b c head)

def nearTenthProfileCheck (test : NearTenthLeaf) (b c : ℕ) : Bool :=
  (squareHeads b c).all (nearTenthHeadCheck test b c)

private theorem near_sixth_catalog_upper {b c p q r s t u : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hu : u ∈ nearExactTwelveSixthCandidates b c p q r s t) : u < 481 * 10 ^ 26 := by
  let coreChoices := nearEightCoreList b c 4 ++ nearFifthHighCoreList b c ++
    nearExactTenSixthHighCoreList b c ++ highCoreList b c
  have hCore : coreChoices.all (fun q => decide (q < 481 * 10 ^ 26)) = true := by
    fin_cases hb <;> fin_cases hc <;> decide +kernel
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hu).1 with hU | hU
  · have hCoreMem : u ∈ coreChoices := by
      simpa only [coreChoices, nearExactTenSixthCoreCandidates, nearExactTwelveSixthHighCoreCandidates,
        nearEightCoreCandidates, nearFifthHighCoreCandidates, nearExactTenSixthHighCoreCandidates,
        Finset.mem_union, List.mem_toFinset, List.mem_append, or_assoc] using hU
    exact of_decide_eq_true (List.all_eq_true.mp hCore u hCoreMem)
  · obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp hU
    unfold nearExactTwelveSixthSourceCandidates at hd
    have hWindow := (List.mem_filter.mp (List.mem_toFinset.mp hd)).1
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hWindow
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hj
    unfold gcdWindowCandidate at hi
    dsimp only at hi
    split at hi
    · simp only [Option.some.injEq] at hi
      rw [← hi]
      rename_i hSize
      exact hSize.2.1
    · contradiction

/-- Each actual first-eight window is reached by the shared prefix traversal. -/
theorem near_tenth_leaf_of_profile_check {b c p q r s t u v w : ℕ} {test : NearTenthLeaf}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (h : NearFourteenEightCatalogs b c p q r s t u v w)
    (hCheck : nearTenthProfileCheck test b c = true) :
    test (nearPrefixProducts b c [p,q,r,s,t,u,v]) [p,q,r,s,t,u,v] w = true := by
  have hHead := squareHead_mem h.first h.second h.third h.firstCut h.secondCut h.thirdCut
  have hs := squareFourth_mem hb hc h.fourth h.fourthCut
  have ht := squareFifth_mem hb hc h.first h.second h.third h.fourth h.fifth h.fifthCut
  have huHi := near_sixth_catalog_upper hb hc h.sixth
  have hu := squareSixth_mem hb hc h.first h.second h.third h.fourth h.fifth h.sixth huHi
  have hvTable : v ∈ beforeEighthTable b c :=
    before_eighth_of_catalogs hb hc h.first h.second h.third h.fourth h.fifth h.sixth h.seventh
      (by simp)
  have hv := squareSeventh_mem hb hc h.seventh hvTable
  have hw := near_tenth_eighth_mem hb hc h
  have hHeadCheck := List.all_eq_true.mp hCheck (p,q,r) hHead
  have hFourth := List.all_eq_true.mp hHeadCheck s hs
  have hFifth := List.all_eq_true.mp hFourth t ht
  have hSixth := List.all_eq_true.mp hFifth u hu
  change nearTenthAtSixth test b c u [p,q,r,s,t,u]
    (nearPrefixProducts b c [p,q,r,s,t,u]) = true at hSixth
  unfold nearTenthAtSixth at hSixth
  rw [if_pos h.sixthThreshold] at hSixth
  have hSeventh := List.all_eq_true.mp hSixth v hv
  unfold nearTenthAtSeventh at hSeventh
  have hT7 : lowerThreshold (extendProducts (nearPrefixProducts b c [p,q,r,s,t,u]) v) ≤
      5 * 10 ^ 30 := h.seventhThreshold
  rw [if_pos hT7] at hSeventh
  exact List.all_eq_true.mp hSeventh w hw

/-- The final modulus test for a fixed candidate tenth exterior. -/
def nearTenthPairCompatible (R : ℕ × ℕ) (z : ℕ) : Bool :=
  let x := lowerThreshold (extendProducts R z) + 1
  decide (z < x ∧ x < 10 ^ 72 ∧ x % 2 = 1 ∧ x + 1 ∣ 2 ^ 240 * 11 ^ 69 * (R.2 * z))

theorem near_tenth_pair_compatible {R : ℕ × ℕ} {z x : ℕ}
    (hx : x = lowerThreshold (extendProducts R z) + 1)
    (hOrder : z < x) (hCap : x < 10 ^ 72) (hOdd : x % 2 = 1)
    (hDiv : x + 1 ∣ 2 ^ 240 * 11 ^ 69 * (R.2 * z)) :
    nearTenthPairCompatible R z = true := by
  unfold nearTenthPairCompatible
  rw [← hx]
  exact decide_eq_true ⟨hOrder,hCap,hOdd,hDiv⟩

#print axioms near_tenth_eighth_mem
#print axioms near_tenth_leaf_of_profile_check
#print axioms near_tenth_pair_compatible

end OMA.Erdos1052Z11NearTenthPrefixTraversal
