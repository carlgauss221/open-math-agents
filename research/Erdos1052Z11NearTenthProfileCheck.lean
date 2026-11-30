import Erdos1052Z11NearTenthPrefixTraversal
import Erdos1052Z11NearTenthSuccessorShape
import Erdos1052Z11NearTenthCoreCatalogBase
import Erdos1052Z11NearTenthCoreCatalogData
import Erdos1052Z11NearTenthSourceCandidates
import Erdos1052Z11NearPrefixProductsEq
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTenthProfileCheck

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearSixteenEleventhWindow
  (core45_near_sixteen_effective_tail_cap core45_near_sixteen_eleventh_window SupportedSuccessor)
open OMA.Erdos1052Z11NearFourBounds (nearProducts near_products_eq near_weight_eq threshold_lt_of_balance)
open OMA.Erdos1052Z11NearTenthPrefixTraversal
  (NearTenthLeaf nearTenthProfileCheck near_tenth_leaf_of_profile_check nearTenthPairCompatible near_tenth_pair_compatible)
open OMA.Erdos1052Z11NearTenthCoreCatalog
  (nearTenthCoreTree nearTenthCoreFloor nearTenthCoreCap)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearTenthSourceCandidates
  (nearTenthEarlierSourceChoices mem_near_tenth_earlier_source_choices_of_shape)
open OMA.Erdos1052Z11NearTenthSuccessorShape (near_tenth_successor_shape)
open OMA.Erdos1052Z11NearPrefixProductsEq (near_successor_quotient_compatible)
open OMA.Erdos1052Z11SeparatedSuccessorSupport (successor_prime_factors_in_prefix)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (coreTreeWindow)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (beforeEighthTree beforeEighthTable before_eighth_of_catalogs
  mem_before_eighth_table)
open OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog (WTree)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private first_floor from Erdos1052Z11ExcludeNearExactSix
open private remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

/-- The quotient of a successor away from its bounded 2- and 11-parts must
divide the product of prior primes and avoid the product of their successors. -/
def nearTenthSuccessorCompatible (R : ℕ × ℕ) (K p : ℕ) : Bool :=
  let u := (p + 1) / (p + 1).gcd K
  decide (u ∣ R.2 ∧ u.Coprime R.1)

abbrev NearTenthSourceWindow := List ℕ → ℕ → ℕ → List ℕ

def nearTenthChoices (b c : ℕ) (sources : NearTenthSourceWindow)
    (prior : List ℕ) (lo hi : ℕ) : List ℕ :=
  coreTreeWindow (nearTenthCoreTree b c) lo hi ++ sources prior lo hi

/-- A leaf checks the admissible tenth exterior and its forced successor in the ordering. -/
def nearTenthLeafCheck (b c : ℕ) (sources : NearTenthSourceWindow) : NearTenthLeaf := fun R7 prior w =>
  let R8 := extendProducts R7 w
  let T := lowerThreshold R8
  if nearTenthSuccessorCompatible R7 (2 ^ 103 * 11 ^ 30) w &&
      decide (R8.1 < 2 * R8.2 ∧ T ≤ 10 ^ 37) then
    (nearTenthChoices b c sources (prior ++ [w]) (max w T) (2 * T + 2)).all fun z =>
      !(nearTenthSuccessorCompatible R8 (2 ^ 124 * 11 ^ 36) z && nearTenthPairCompatible R8 z)
  else true

private theorem succ_lt_of_odd_lt {a b : ℕ} (ha : Odd a) (hb : Odd b) (h : a < b) : a + 1 < b := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  omega

/-- The core part of the tenth catalogue must cover every supported prime in the requested window. -/
def NearTenthCoreWindowCovers (b c : ℕ) : Prop :=
  ∀ (z a j lo hi : ℕ) (F : Finset ℕ), z.Prime → nearTenthCoreFloor < z → z < nearTenthCoreCap →
    F ⊆ availableFactors b c → F.card ≤ 3 → 1 ≤ a → a ≤ 124 → j ≤ 36 →
    z + 1 = 2 ^ a * 11 ^ j * (∏ f ∈ F, f) → lo < z → z ≤ hi →
    z ∈ coreTreeWindow (nearTenthCoreTree b c) lo hi

/-- The finite profile check suffices to exclude sixteen exterior primes in
its close-prime branch, given coverage of the core and earlier-prime windows. -/
theorem near_sixteen_impossible_of_tenth_profile_check {n b c : ℕ} {sources : NearTenthSourceWindow}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hCoreWindow : NearTenthCoreWindowCovers b c)
    (hSources : ∀ (prior : List ℕ) (lo hi z : ℕ),
      (∀ d ∈ prior, d ∈ (beforeEighthTree b c).toList ++ (WTree b c).toList) →
      z.Prime → z ∈ nearTenthEarlierSourceChoices b c prior lo hi → lo < z → z ≤ hi →
      z ∈ sources prior lo hi)
    (hCheck : nearTenthProfileCheck (nearTenthLeafCheck b c sources) b c = true) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → False := by
  dsimp only
  intro hCount
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := insert c (coreWith2179742219647188991 b)
  obtain ⟨hCP, _⟩ := core45_near_sixteen_effective_tail_cap h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨p,q,r,s,t,u,v,w,z,x,hCat,hOrder,hOuter,hR8,hT8,hT8z,hZCut,_,hzPrime,hZS,_,
    hx,_,hzx,hXHi,hXEq,_,hXDiv,hTail⟩ :=
    core45_near_sixteen_eleventh_window h hS hm4 he4 hb hCore hc hcD hCount
  let prior : List ℕ := [p,q,r,s,t,u,v]
  let ys := prior ++ [w]
  let D7 := C ∪ prior.toFinset
  let D8 := C ∪ ys.toFinset
  let R7 := nearPrefixProducts b c prior
  let R8 := extendProducts R7 w
  change (ys ++ [z]).Pairwise (· < ·) at hOrder
  change (∀ d ∈ ys ++ [z], d ∈ P \ C) at hOuter
  change SupportedSuccessor D8 z at hZS
  change x ∈ P \ insert z D8 at hx
  change (∀ d ∈ P \ insert x (insert z D8), 10 ^ 431 < d) at hTail
  have hInY (d : ℕ) (hd : d ∈ ys) : d ∈ P \ C := hOuter d (List.mem_append_left _ hd)
  have hInPrior (d : ℕ) (hd : d ∈ prior) : d ∈ P \ C := hInY d (List.mem_append_left _ hd)
  have hOrdY := (List.pairwise_append.mp hOrder).1
  have hOrdPrior := (List.pairwise_append.mp hOrdY).1
  have hwY : w ∈ ys := List.mem_append_right _ (by simp)
  have hwz : w < z := (List.pairwise_append.mp hOrder).2.2 w hwY z (by simp)
  have hwu : w ∉ prior := fun hw => (lt_irrefl w) ((List.pairwise_append.mp hOrdY).2.2 w hw w (by simp))
  have hzu : z ∉ ys := fun hz => (lt_irrefl z) ((List.pairwise_append.mp hOrder).2.2 z hz z (by simp))
  have hwP := (Finset.mem_sdiff.mp (hInY w hwY)).1
  have hzPC := hOuter z (List.mem_append_right _ (by simp))
  have hzP := (Finset.mem_sdiff.mp hzPC).1
  have hpC := hInPrior p (by simp [prior])
  have hwOut : w ∈ P \ D7 := Finset.mem_sdiff.mpr ⟨hwP, fun hwD =>
    (Finset.mem_union.mp hwD).elim (Finset.mem_sdiff.mp (hInY w hwY)).2 (fun hwL => hwu (List.mem_toFinset.mp hwL))⟩
  have hzOut : z ∈ P \ D8 := Finset.mem_sdiff.mpr ⟨hzP, fun hzD =>
    (Finset.mem_union.mp hzD).elim (Finset.mem_sdiff.mp hzPC).2 (fun hzL => hzu (List.mem_toFinset.mp hzL))⟩
  have hD8Eq : insert w D7 = D8 := by
    ext d
    simp [D7, D8, ys, or_comm]
  have hD7P : D7 ⊆ P := Finset.union_subset hCP
    (fun d hd => (Finset.mem_sdiff.mp (hInPrior d (List.mem_toFinset.mp hd))).1)
  have hD8P : D8 ⊆ P := Finset.union_subset hCP
    (fun d hd => (Finset.mem_sdiff.mp (hInY d (List.mem_toFinset.mp hd))).1)
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  have hDen : 0 < (nearProducts b c).2 := by
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun d hd => (hP d (hCP hd)).1.pos
  have hpFloor := (first_floor hb hc).trans_lt
    (threshold_lt_of_balance hCP hpC (hP p (Finset.mem_sdiff.mp hpC).1).1.pos hDen
      (near_weight_eq hb hc hP hCP) (abundance_eq_of_balance hP E))
  have hFloor (d : ℕ) (hd : d ∈ ys) : 41000000000000000000 < d := by
    change d ∈ ([p,q,r,s,t,u,v,w] : List ℕ) at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hpFloor
    · exact hpFloor.trans ((List.pairwise_cons.mp hOrdY).1 d hd)
  have hzFloor := (hFloor w hwY).trans hwz
  have hzUpper : z < 2 * 10 ^ 37 + 3 := by omega
  have hwUpper : w < 201 * 10 ^ 29 :=
    (hCat.eighthCut.trans_le (remaining_count_cutoff_mono (k := 4) hCat.seventhThreshold)).trans (by decide)
  have hOdd (d : ℕ) (hd : d ∈ P) : Odd d := (hP d hd).1.odd_of_ne_two (hP d hd).2
  have hwAfter (d : ℕ) (hd : d ∈ P \ insert w D7) : w + 1 < d := by
    rw [hD8Eq] at hd
    obtain ⟨hdP, hdOut⟩ := Finset.mem_sdiff.mp hd
    by_cases hzEq : d = z
    · rw [hzEq]
      exact succ_lt_of_odd_lt (hOdd w hwP) (hOdd z hzP) hwz
    by_cases hxEq : d = x
    · rw [hxEq]
      exact succ_lt_of_odd_lt (hOdd w hwP) (hOdd x (Finset.mem_sdiff.mp hx).1) (hwz.trans hzx)
    have hdLate : d ∈ P \ insert x (insert z D8) := Finset.mem_sdiff.mpr
      ⟨hdP, fun hIn => (Finset.mem_insert.mp hIn).elim hxEq
        (fun hIn' => (Finset.mem_insert.mp hIn').elim hzEq hdOut)⟩
    exact ((Nat.succ_le_of_lt hwUpper).trans (by decide : 201 * 10 ^ 29 ≤ (10 : ℕ) ^ 431)).trans_lt
      (hTail d hdLate)
  have hwCompat : nearTenthSuccessorCompatible R7 (2 ^ 103 * 11 ^ 30) w = true := by
    apply decide_eq_true
    exact near_successor_quotient_compatible (a := 103) (k := 30)
      hb hc (hOrdPrior.imp ne_of_lt) (fun d hd => (Finset.mem_sdiff.mp (hInPrior d hd)).2)
      hP E hD7P hwOut (successor_prime_factors_in_prefix hP E hwOut hwAfter)
      ((Nat.succ_le_of_lt hwUpper).trans_lt (by decide))
      ((Nat.succ_le_of_lt hwUpper).trans_lt (by decide))
  have hzCompat : nearTenthSuccessorCompatible R8 (2 ^ 124 * 11 ^ 36) z = true := by
    apply decide_eq_true
    exact near_successor_quotient_compatible (a := 124) (k := 36)
      hb hc (hOrdY.imp ne_of_lt) (fun d hd => (Finset.mem_sdiff.mp (hInY d hd)).2)
      hP E hD8P hzOut (fun d hd hd2 hd11 hDiv => (hZS d hd hd2 hd11 hDiv).1)
      ((Nat.succ_le_of_lt hzUpper).trans_lt (by decide))
      ((Nat.succ_le_of_lt hzUpper).trans_lt (by decide))
  have hzShape := near_tenth_successor_shape hP E hm4 he4 hb hc hCP
    (fun d hd => hInY d (List.mem_toFinset.mp hd))
    (fun d hd => (hFloor d (List.mem_toFinset.mp hd)).le) hzOut
    (fun d hd hd2 hd11 hDiv => (hZS d hd hd2 hd11 hDiv).1) hzUpper
  have hLo : max w (lowerThreshold R8) < z := max_lt_iff.mpr ⟨hwz,hT8z⟩
  have hHi : z ≤ 2 * lowerThreshold R8 + 2 := Nat.le_of_lt_succ hZCut
  have hOwners (d : ℕ) (hd : d ∈ ys) :
      d ∈ (beforeEighthTree b c).toList ++ (WTree b c).toList := by
    rcases List.mem_append.mp hd with hdPrior | hdW
    · apply List.mem_append_left
      exact mem_before_eighth_table.mp (before_eighth_of_catalogs hb hc hCat.first hCat.second
        hCat.third hCat.fourth hCat.fifth hCat.sixth hCat.seventh (by simpa [prior] using hdPrior))
    · rw [List.mem_singleton.mp hdW]
      exact List.mem_append_right _ hCat.eighth
  have hzChoices : z ∈ nearTenthChoices b c sources ys (max w (lowerThreshold R8)) (2 * lowerThreshold R8 + 2) := by
    rcases hzShape with ⟨a,j,F,ha,haUp,hj,hF,hCard,hEq⟩ | ⟨a,j,d,f,ha,_,_,hd,hf,hEq⟩
    · exact List.mem_append_left _ (hCoreWindow z a j _ _ F
        hzPrime hzFloor hzUpper hF hCard ha haUp hj hEq hLo hHi)
    · exact List.mem_append_right _ (hSources _ _ _ _ hOwners hzPrime
        (mem_near_tenth_earlier_source_choices_of_shape hb hc
          (List.mem_toFinset.mp hd) (hFloor d (List.mem_toFinset.mp hd)).le hf
          hzPrime hzFloor hzUpper ha hEq hLo hHi) hLo hHi)
  have hXOdd : x % 2 = 1 := by
    obtain ⟨i,hi⟩ := hOdd x (Finset.mem_sdiff.mp hx).1
    omega
  have hPair : nearTenthPairCompatible R8 z = true :=
    near_tenth_pair_compatible hXEq hzx hXHi hXOdd hXDiv
  have hLeaf := near_tenth_leaf_of_profile_check hb hc hCat hCheck
  change nearTenthLeafCheck b c sources R7 prior w = true at hLeaf
  have hCut : R8.1 < 2 * R8.2 ∧ lowerThreshold R8 ≤ 10 ^ 37 := ⟨hR8,hT8⟩
  have hSwitch : (nearTenthSuccessorCompatible R7 (2 ^ 103 * 11 ^ 30) w &&
      decide ((extendProducts R7 w).1 < 2 * (extendProducts R7 w).2 ∧
        lowerThreshold (extendProducts R7 w) ≤ 10 ^ 37)) = true :=
    by
      rw [hwCompat, show decide ((extendProducts R7 w).1 < 2 * (extendProducts R7 w).2 ∧
        lowerThreshold (extendProducts R7 w) ≤ 10 ^ 37) = true from decide_eq_true hCut]
      rfl
  unfold nearTenthLeafCheck at hLeaf
  rw [if_pos hSwitch] at hLeaf
  have hImpossible := List.all_eq_true.mp hLeaf z hzChoices
  change (!(nearTenthSuccessorCompatible R8 (2 ^ 124 * 11 ^ 36) z &&
    nearTenthPairCompatible R8 z)) = true at hImpossible
  rw [hzCompat, hPair] at hImpossible
  exact Bool.noConfusion hImpossible

#print axioms near_sixteen_impossible_of_tenth_profile_check

end OMA.Erdos1052Z11NearTenthProfileCheck
