import Erdos1052Z11NearSixteenEleventhWindow
import Erdos1052Z11NearLargeTailRawGap
import Erdos1052Z11NearTenthPrefixTraversal
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFifthTailGap

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearSixteenEleventhWindow
  (core45_near_sixteen_effective_tail_cap core45_near_sixteen_eleventh_window)
open OMA.Erdos1052Z11NearFourteenNinthCut (NearFourteenEightCatalogs)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearSixteenRelativeSeedBound (core45_near_sixteen_eleven_ge_838)
open OMA.Erdos1052Z11NearSixteenLowHalfIndices
  (nearRefinedLowBinarySurvivors core45_near_sixteen_refined_low_half_indices)
open OMA.Erdos1052Z11NearLargeTailRawGap (core45_large_tail_raw_gap_tight)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open private remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts
open private near_sixth_catalog_upper from Erdos1052Z11NearTenthPrefixTraversal
open private W from Erdos1052Z11Without240283
open private weight_ratio from Erdos1052Z11FifthPrefixGapSieve
open private prefix_weight_lt_two from Erdos1052Z11NearFourBounds
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 1500

/-- The narrow catalogue provides a prefix of five followed by five bounded
primes. The remaining exteriors and seed factors determine the small interval
for the abundance of this finite part. -/
theorem core45_near_fifth_tail_gap {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
    ∃ p q r s t u v w z x : ℕ,
      let R := nearPrefixProducts b c [p,q,r,s,t]
      let Y := u*v*w*z*x
      let Z := (u+1)*(v+1)*(w+1)*(z+1)*(x+1)
      let gap := 2 - ((R.1 : ℚ) / R.2) * ((Z : ℚ) / Y)
      NearFourteenEightCatalogs b c p q r s t u v w ∧
      u < 481 * 10 ^ 26 ∧ v < 851 * 10 ^ 27 ∧ w < 201 * 10 ^ 29 ∧
      z < 2 * 10 ^ 37 + 3 ∧ x < 10 ^ 72 ∧ 0 < Y ∧ 0 < R.2 ∧
      0 < gap ∧ gap < 1 / (10 : ℚ) ^ 428 := by
  dsimp only
  intro hCount
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let C' := insert c C
  let m := padicValNat 2 n
  let e := n.factorization 11
  obtain ⟨hCP, _⟩ := core45_near_sixteen_effective_tail_cap h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨p,q,r,s,t,u,v,w,z,x,hCat,hOrder,hOuter,_,hT8,_,hZCut,_,_,_,_,hx,_,_,hXHi,_,_,_,hTail⟩ :=
    core45_near_sixteen_eleventh_window h hS hm4 he4 hb hCore hc hcD hCount
  let ys : List ℕ := [p,q,r,s,t,u,v,w]
  let D8 := C' ∪ ys.toFinset
  let D := insert x (insert z D8)
  let R5 := nearPrefixProducts b c [p,q,r,s,t]
  let R8 := nearPrefixProducts b c ys
  let Y := u*v*w*z*x
  let Z := (u+1)*(v+1)*(w+1)*(z+1)*(x+1)
  change (ys ++ [z]).Pairwise (· < ·) at hOrder
  change (∀ d ∈ ys ++ [z], d ∈ P \ C') at hOuter
  change x ∈ P \ insert z D8 at hx
  change (∀ d ∈ P \ D, 10 ^ 431 < d) at hTail
  have hxP := (Finset.mem_sdiff.mp hx).1
  have hxOut := (Finset.mem_sdiff.mp hx).2
  have hzC := hOuter z (List.mem_append_right _ (by simp))
  have hzP := (Finset.mem_sdiff.mp hzC).1
  have hyIn (d : ℕ) (hd : d ∈ ys) : d ∈ P \ C' := hOuter d (List.mem_append_left _ hd)
  have hYOrd := (List.pairwise_append.mp hOrder).1
  have hyUnique := hYOrd.imp ne_of_lt
  have hzOut : z ∉ D8 := fun hzD => (Finset.mem_union.mp hzD).elim (Finset.mem_sdiff.mp hzC).2
    (fun hzY => (lt_irrefl z) ((List.pairwise_append.mp hOrder).2.2 z (List.mem_toFinset.mp hzY) z (by simp)))
  have hD8P : D8 ⊆ P := Finset.union_subset hCP (fun d hd =>
    (Finset.mem_sdiff.mp (hyIn d (List.mem_toFinset.mp hd))).1)
  have hDSub : D ⊆ P := Finset.insert_subset hxP (Finset.insert_subset hzP hD8P)
  have hDisjoint : Disjoint C' ys.toFinset := Finset.disjoint_left.mpr fun d hd hdy =>
    (Finset.mem_sdiff.mp (hyIn d (List.mem_toFinset.mp hdy))).2 hd
  have hDCard : D.card = C.card + 11 := by
    change (insert x (insert z (insert c C ∪ ys.toFinset))).card = C.card + 11
    rw [Finset.card_insert_of_notMem hxOut, Finset.card_insert_of_notMem hzOut,
      Finset.card_union_of_disjoint hDisjoint, Finset.card_insert_of_notMem (near_core_data hb hc).1,
      List.toFinset_card_of_nodup hyUnique]
    rfl
  have hRestCard : (P \ D).card ≤ 5 := by
    have hCSplit := Finset.card_sdiff_add_card_eq_card ((Finset.subset_insert c C).trans hCP)
    change (P \ C).card + C.card = P.card at hCSplit
    have hDSplit := Finset.card_sdiff_add_card_eq_card hDSub
    change (P \ C).card ≤ 16 at hCount
    omega
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  have hBal := abundance_eq_of_balance hP E
  have heLo : 838 ≤ e := core45_near_sixteen_eleven_ge_838 h hS hm4 he4 hb hCore hc hcD hCount
  have hmLo : 5114 ≤ m := by
    have hIndex := core45_near_sixteen_refined_low_half_indices h hS hm4 he4 hb hCore hc hcD hCount
    have hCut := (by decide +kernel : ∀ j ∈ nearRefinedLowBinarySurvivors, 2557 ≤ j) _ hIndex
    change 2557 ≤ m / 2 at hCut
    omega
  have hRaw := core45_large_tail_raw_gap_tight hDSub hRestCard (fun p hp => (hTail p hp).le) hmLo heLo hBal
  have hRawPos := sub_pos.mpr (prefix_weight_lt_two hDSub hBal)
  obtain ⟨hDen8,hWeight8⟩ := near_prefix_products_data hP hb hc hCP hyUnique hyIn
  have huP := (Finset.mem_sdiff.mp (hyIn u (by simp [ys]))).1
  have hvP := (Finset.mem_sdiff.mp (hyIn v (by simp [ys]))).1
  have hwP := (Finset.mem_sdiff.mp (hyIn w (by simp [ys]))).1
  have huPos := (hP u huP).1.pos
  have hvPos := (hP v hvP).1.pos
  have hwPos := (hP w hwP).1.pos
  have hzPos := (hP z hzP).1.pos
  have hxPos := (hP x hxP).1.pos
  have hYPos : 0 < Y := by dsimp only [Y]; positivity
  have hR8 : R8 = (R5.1*(u+1)*(v+1)*(w+1), R5.2*u*v*w) := rfl
  have hBPos : 0 < R5.2 := by
    change 0 < R8.2 at hDen8
    have hFull : 0 < R5.2*u*v*w := by simpa only [hR8] using hDen8
    by_contra! hNo
    have hZero : R5.2 = 0 := Nat.eq_zero_of_le_zero hNo
    simp [hZero] at hFull
  change (∏ d ∈ D8, W d) = (R8.1 : ℚ) / R8.2 at hWeight8
  have hW : (∏ d ∈ D, W d) = ((R5.1 : ℚ) / R5.2) * ((Z : ℚ) / Y) := by
    dsimp only [D]
    rw [Finset.prod_insert hxOut, Finset.prod_insert hzOut, hWeight8, weight_ratio hxPos,
      weight_ratio hzPos, hR8]
    dsimp only [Y, Z, Prod.fst, Prod.snd]
    push_cast
    field_simp
  rw [hW] at hRaw hRawPos
  have huHi := near_sixth_catalog_upper hb hc hCat.sixth
  have hvHi : v < 851 * 10 ^ 27 := (Finset.mem_filter.mp hCat.seventh).2.2.2.2.1
  have hwHi : w < 201 * 10 ^ 29 :=
    (hCat.eighthCut.trans_le (remaining_count_cutoff_mono (k := 4) hCat.seventhThreshold)).trans (by decide)
  have hzHi : z < 2 * 10 ^ 37 + 3 := by omega
  exact ⟨p,q,r,s,t,u,v,w,z,x,hCat,huHi,hvHi,hwHi,hzHi,hXHi,hYPos,hBPos,hRawPos,hRaw⟩

#print axioms core45_near_fifth_tail_gap

end OMA.Erdos1052Z11NearFifthTailGap
