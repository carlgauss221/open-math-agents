import Erdos1052Z11NearSquareExclusionSupport
import Erdos1052Z11NearFourteenNinthCut
import Erdos1052Z11OrderedAbsoluteRationalGap
import Erdos1052Z11FarFourteenAbundanceClosure
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourteenElevenSmall

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourteenNinthCut
  (NearFourteenEightCatalogs near_fourteen_ninth_cut_with_catalogs_of_tail_cap)
open OMA.Erdos1052Z11NearEffectiveTailCap (NearEffectiveTailCap)
open OMA.Erdos1052Z11NearFourteenTenSmallExteriors (near_prefix_in_original_exterior)
open OMA.Erdos1052Z11NearFourteenTailCap (near_fourteen_tail_cap_through_10_pow_38)
open OMA.Erdos1052Z11NearTenPrefixBudget (near_ten_prefix_budget)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearFourBounds (threshold_lt_of_balance)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11SquareNinthGap (square_ninth_gap_bound_of_check)
open OMA.Erdos1052Z11NearSquareTraversal (squareProfileCheck)
open OMA.Erdos1052Z11NearSquareExclusionSupport (eighth_gap_check_of_catalogs)
open OMA.Erdos1052Z11OrderedAbsoluteRationalGap (ordered_gap_of_pair)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance seedRatio)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11LargeTailAbundanceGap (large_tail_abundance_factor_le)
open OMA.Erdos1052Z11FarFourteenAbundanceClosure (core45_tail_impossible_of_eleven_small_exteriors)
open private W weight_one from Erdos1052Z11Without240283
open private ratio_weight from Erdos1052Z11EightExteriorSixGapSieve
open private prefix_weight_lt_two from Erdos1052Z11NearFourBounds
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option exponentiation.threshold 5100

private theorem prefix_insert_union (C S : Finset ℕ) (c z : ℕ) :
    insert z (insert c C ∪ S) = C ∪ insert c (S ∪ {z}) := by
  ext a
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  tauto

/-- A raw abundance gap for a cataloged ninth exterior in the smaller ordered window. -/
def NearOrderedNinthGap (n b c : ℕ) : Prop :=
  ∀ {p q r s t u v w z : ℕ},
    let P := (n.primeFactors.erase 2).filter (fun a => ¬ a ∈ ({11} : Finset ℕ))
    let C' := insert c (coreWith2179742219647188991 b)
    let D7 := C' ∪ ([p,q,r,s,t,u,v] : List ℕ).toFinset
    let m := padicValNat 2 n
    let e := n.factorization 11
    let R7 := nearPrefixProducts b c [p,q,r,s,t,u,v]
    let R8 := extendProducts R7 w
    (∀ a ∈ P, a.Prime ∧ a ≠ 2) →
    ((2 ^ m + 1) * (1 + 11 ^ e) * ∏ a ∈ P, (a + 1) = 2 ^ (m + 1) * 11 ^ e * ∏ a ∈ P, a) →
    11 ∉ P → m % 4 = 2 → e % 4 = 2 → b ∈ partners → c ∈ closePrimes → C' ⊆ P →
    NearFourteenEightCatalogs b c p q r s t u v w →
    (∀ a ∈ [p,q,r,s,t,u,v,w,z], a ∈ P \ C') →
    ([p,q,r,s,t,u,v,w,z] : List ℕ).Pairwise (· < ·) →
    w ∈ P \ D7 → (∀ a ∈ P \ D7, w ≤ a) →
    u < 481 * 10 ^ 26 → w < 201 * 10 ^ 29 → z < 3 * 10 ^ 37 + 7 →
    0 < R7.2 → 0 < w → R8.1 < 2 * R8.2 → w < z → lowerThreshold R8 < z →
    w ≤ 2 * lowerThreshold R7 + 2 →
    (1 : ℚ) / 2 ^ 232 < 2 - (((R8.1 : ℚ) / R8.2) * W z)

/-- The verified profile traversal supplies the ordered-window gap. -/
theorem near_ordered_ninth_gap_of_profile_check {n b c : ℕ}
    (hCheck : squareProfileCheck b c = true) : NearOrderedNinthGap n b c := by
  unfold NearOrderedNinthGap
  intro p q r s t u v w z
  dsimp only
  intro _ _ _ _ _ hb hc _ hCat _ _ _ _ huHi hwHi _ hDen7 hwPos hGap8 hwz hzAbove hwOrder
  exact square_ninth_gap_bound_of_check hDen7 hwPos hGap8 hwz hzAbove
    (eighth_gap_check_of_catalogs hb hc hCheck hCat huHi hwHi hwOrder)

/-- An ordered-window gap gives a raw abundance gap for every actual ninth exterior. -/
theorem near_ten_small_with_ninth_gap_of_tail_cap {n b c k : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hOrdered : NearOrderedNinthGap n b c)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ k)
    (hDP : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      insert c (coreWith2179742219647188991 b) ⊆ P)
    (hTail : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      NearEffectiveTailCap P (insert c (coreWith2179742219647188991 b))) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    ∃ U ⊆ T, U.card = 10 ∧ (∀ p ∈ U, p < 10 ^ 39) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 840 ∧ (∏ p ∈ U, p) ≤ 10 ^ 265 ∧
      (1 : ℚ) / 2 ^ 232 < 2 - (∏ p ∈ C ∪ U, W p) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let C' := insert c C
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  have hAbundance := abundance_eq_of_balance hP E
  have hC'P : C' ⊆ P := hDP
  obtain ⟨p,q,r,s,t,u,v,w,z,hOuter,hOrder,hzOut,hzMin,_,
    hpHi,hqHi,hrHi,hsHi,htHi,huHi,hvHi,hwHi,hzHi,hCat⟩ :=
    near_fourteen_ninth_cut_with_catalogs_of_tail_cap h hS hm4 he4 hb hCore hc hcD
      hCount hDP hTail
  let xs : List ℕ := [p,q,r,s,t,u,v,w]
  let D := C' ∪ xs.toFinset
  let U := ([c,p,q,r,s,t,u,v,w,z] : List ℕ).toFinset
  let R7 := nearPrefixProducts b c [p,q,r,s,t,u,v]
  let R8 := extendProducts R7 w
  have hOrderTail : ([w,z] : List ℕ).Pairwise (· < ·) :=
    hOrder.sublist (List.sublist_append_right [p,q,r,s,t,u,v] [w,z])
  have hwz : w < z := by simpa using hOrderTail
  have hOuter8 (a : ℕ) (ha : a ∈ xs) : a ∈ P \ C' := hOuter a (List.mem_append_left [z] ha)
  have hNodup9 : (xs ++ [z]).Nodup := hOrder.imp ne_of_lt
  have hNodup8 := (List.nodup_append'.mp hNodup9).1
  let U7 := ([p,q,r,s,t,u,v] : List ℕ).toFinset
  let D7 := C' ∪ U7
  have hDShape : D = insert w D7 := by
    ext a
    simp [D,D7,U7,xs,or_left_comm]
  have hwOuter : w ∈ P \ C' := hOuter8 w (by simp [xs])
  have hwNotU : w ∉ U7 := by
    intro hwU
    have hNodup7w : (([p,q,r,s,t,u,v] : List ℕ) ++ [w]).Nodup := hNodup8
    exact List.disjoint_left.mp (List.disjoint_of_nodup_append hNodup7w)
      (List.mem_toFinset.mp hwU) (by simp)
  have hwOut : w ∈ P \ D7 := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hwOuter).1,
    fun hwD7 => (Finset.mem_union.mp hwD7).elim (Finset.mem_sdiff.mp hwOuter).2 hwNotU⟩
  have hwMin (a : ℕ) (ha : a ∈ P \ D7) : w ≤ a := by
    by_cases hEq : a = w
    · rw [hEq]
    · obtain ⟨haP, ha7⟩ := Finset.mem_sdiff.mp ha
      have haD : a ∉ D := by
        rw [hDShape, Finset.mem_insert]
        exact not_or.mpr ⟨hEq, ha7⟩
      exact hwz.le.trans (hzMin a (Finset.mem_sdiff.mpr ⟨haP, haD⟩))
  have hNo11 : 11 ∉ P := by simp [P]
  have hPrefixP : D ⊆ P := Finset.union_subset hC'P fun a ha =>
    (Finset.mem_sdiff.mp (hOuter8 a (List.mem_toFinset.mp ha))).1
  obtain ⟨hDen8,hWeight⟩ := near_prefix_products_data hP hb hc hC'P hNodup8 hOuter8
  change 0 < R8.2 at hDen8
  change (∏ a ∈ D, W a) = (R8.1 : ℚ) / R8.2 at hWeight
  have hRaw := prefix_weight_lt_two hPrefixP hAbundance
  rw [hWeight, div_lt_iff₀ (show (0 : ℚ) < R8.2 by exact_mod_cast hDen8)] at hRaw
  have hGap8 : R8.1 < 2 * R8.2 := by exact_mod_cast hRaw
  have hzP : z ∈ P := (Finset.mem_sdiff.mp hzOut).1
  have hzD : z ∉ D := (Finset.mem_sdiff.mp hzOut).2
  have hzAbove : lowerThreshold R8 < z :=
    threshold_lt_of_balance hPrefixP hzOut (hP z hzP).1.pos hDen8 hWeight hAbundance
  have hwPos : 0 < w := (Nat.zero_le _).trans_lt hCat.eighthLower
  have hDen7 : 0 < R7.2 := Nat.pos_of_ne_zero fun hZero => by
    change 0 < R7.2 * w at hDen8
    simp only [hZero, Nat.zero_mul, lt_irrefl] at hDen8
  have hNinth : (1 : ℚ) / 2 ^ 232 < 2 - (((R8.1 : ℚ) / R8.2) * W z) := by
    by_cases hWOrder : w ≤ 2 * lowerThreshold R7 + 2
    · exact hOrdered hP E hNo11 hm4 he4 hb hc hC'P hCat hOuter hOrder hwOut hwMin huHi hwHi hzHi
        hDen7 hwPos hGap8 hwz hzAbove hWOrder
    · have hGap7 : R7.1 < 2 * R7.2 := by
        apply Nat.lt_of_mul_lt_mul_right (a := w)
        change R7.1 * (w + 1) < 2 * (R7.2 * w) at hGap8
        rw [Nat.mul_assoc]
        exact (Nat.mul_le_mul_left R7.1 (Nat.le_succ w)).trans_lt hGap8
      have hBound := ordered_gap_of_pair (A := R7.1) (B := R7.2)
        hGap7 hCat.seventhThreshold hwPos hwz hwHi.le (Nat.lt_of_not_ge hWOrder)
      have hExtend : ((R7.1 : ℚ) / R7.2) * W w = (R8.1 : ℚ) / R8.2 :=
        ratio_weight hwPos
      rw [← hExtend]
      exact hBound
  obtain ⟨hDistinct,hU⟩ := near_prefix_in_original_exterior hb hc
    (hC'P (Finset.mem_insert_self c C)) (hOrder.imp ne_of_lt) hOuter
  obtain ⟨hCard,hSmall,hVal,hProd⟩ :=
    near_ten_prefix_budget hDistinct hc hpHi hqHi hrHi hsHi htHi huHi hvHi hwHi hzHi
  have hUForm : U = insert c (xs.toFinset ∪ {z}) := by
    change (c :: (xs ++ [z])).toFinset = _
    have hZSet : ([z] : List ℕ).toFinset = {z} := by simp
    rw [List.toFinset_cons, List.toFinset_append, hZSet]
  have hUnion : insert z D = C ∪ U := by
    rw [hUForm]
    exact prefix_insert_union C xs.toFinset c z
  have hW : (∏ a ∈ C ∪ U, W a) = ((R8.1 : ℚ) / R8.2) * W z := by
    rw [← hUnion, Finset.prod_insert hzD, hWeight, mul_comm]
  exact ⟨U,hU,hCard,hSmall,hVal,hProd,hW.symm ▸ hNinth⟩

/-- The gap estimate with the tail budget of the fourteen-exterior case. -/
theorem near_ten_small_with_ninth_gap_of_ordered_gap {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11)
    (hOrdered : NearOrderedNinthGap n b c) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    T.card ≤ 14 → ∃ U ⊆ T, U.card = 10 ∧ (∀ p ∈ U, p < 10 ^ 39) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 840 ∧ (∏ p ∈ U, p) ≤ 10 ^ 265 ∧
      (1 : ℚ) / 2 ^ 232 < 2 - (∏ p ∈ C ∪ U, W p) := by
  dsimp only
  intro hCount
  obtain ⟨hDP, _, _, _, _, hTail⟩ :=
    near_fourteen_tail_cap_through_10_pow_38 h hS hm4 he4 hb hCore hc hcD he382 hCount
  exact near_ten_small_with_ninth_gap_of_tail_cap h hS hm4 he4 hb hCore hc hcD hOrdered
    hCount hDP hTail

/-- A gap above the correction from four very large primes forces an eleventh small prime. -/
theorem near_eleven_small_of_ordered_gap {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11)
    (hOrdered : NearOrderedNinthGap n b c) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → ∃ V ⊆ T, V.card = 11 ∧ (∀ p ∈ V, p < 10 ^ 72) ∧
      (∑ p ∈ V, padicValNat 2 (p + 1)) ≤ 1083 ∧ (∏ p ∈ V, p) ≤ 10 ^ 337 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let L : ℕ := 2 ^ 239
  change T.card ≤ 14 → _
  intro hCount
  obtain ⟨U,hU,hCard,hSmall,hVal,hProd,hGap⟩ :=
    near_ten_small_with_ninth_gap_of_ordered_gap h hS hm4 he4 hb hCore hc hcD he382 hOrdered hCount
  obtain ⟨hP,E,hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hAbundance := abundance_eq_of_balance hP E
  let D := C ∪ U
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hRest : P \ D = T \ U := by
    change P \ (C ∪ U) = (P \ C) \ U
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hTailCard : (P \ D).card ≤ 4 := by
    rw [hRest, Finset.card_sdiff_of_subset hU, hCard]
    exact Nat.sub_le_sub_right hCount 10
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hmPow : L ≤ 2 ^ m := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 239 ≤ m)
  have hePow : L ≤ 11 ^ e := (by decide +kernel : L ≤ 11 ^ 382).trans
    (Nat.pow_le_pow_right (by decide) he382)
  obtain ⟨x,hx,hxL⟩ : ∃ x ∈ T \ U, x < L := by
    by_contra! hNo
    have hTail (p : ℕ) (hp : p ∈ P \ D) : L ≤ p := hNo p (hRest ▸ hp)
    let F := seedRatio m e * ∏ p ∈ P \ D, W p
    let R := ∏ p ∈ D, W p
    have hRPos : 0 ≤ R := Finset.prod_nonneg (fun p _ => zero_le_one.trans (weight_one p))
    have hRHi : R ≤ 2 := by linarith only [hGap, show (0 : ℚ) < 1 / 2 ^ 232 by positivity]
    have hFHi : F ≤ 1 + 63 / (L : ℚ) :=
      large_tail_abundance_factor_le (by decide +kernel) hTailCard hTail hmPow hePow
    have hEq : F * R = 2 := by
      change (seedRatio m e * ∏ p ∈ P \ D, W p) * (∏ p ∈ D, W p) = 2
      rw [mul_assoc, Finset.prod_sdiff hDP, hAbundance]
    have hGapBound : 2 - R ≤ 126 / (L : ℚ) := calc
      _ = (F - 1) * R := by rw [← hEq]; ring
      _ ≤ (63 / (L : ℚ)) * R := mul_le_mul_of_nonneg_right (by linarith only [hFHi]) hRPos
      _ ≤ (63 / (L : ℚ)) * 2 := mul_le_mul_of_nonneg_left hRHi (by positivity)
      _ = _ := by ring
    exact (hGapBound.trans_lt (by decide +kernel : (126 : ℚ) / (L : ℚ) < 1 / 2 ^ 232)).not_ge hGap.le
  obtain ⟨hxT,hxU⟩ := Finset.mem_sdiff.mp hx
  let V := insert x U
  have hxHi : x < (10 : ℕ) ^ 72 := hxL.trans (by decide +kernel)
  have hxVal : padicValNat 2 (x + 1) ≤ 239 :=
    binary_weight_le_of_bound hxL (by decide +kernel)
  refine ⟨V,Finset.insert_subset hxT hU,?_,?_,?_,?_⟩
  · change (insert x U).card = 11
    rw [Finset.card_insert_of_notMem hxU, hCard]
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hxHi
    · exact (hSmall p hp).trans_le (by decide +kernel)
  · change (∑ p ∈ insert x U, padicValNat 2 (p + 1)) ≤ 1083
    rw [Finset.sum_insert hxU]
    exact (Nat.add_le_add hxVal hVal).trans (by decide)
  · change (∏ p ∈ insert x U, p) ≤ 10 ^ 337
    rw [Finset.prod_insert hxU, show (10 : ℕ) ^ 337 = 10 ^ 72 * 10 ^ 265 from pow_add 10 72 265]
    exact Nat.mul_le_mul hxHi.le hProd

/-- A ninth-prime gap excludes all fourteen-exterior cases in a close profile. -/
theorem near_fourteen_impossible_of_ordered_gap {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11)
    (hOrdered : NearOrderedNinthGap n b c) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 14 → False := by
  dsimp only
  intro hCount
  exact core45_tail_impossible_of_eleven_small_exteriors h hS hm4 he4 hb hCore he382 hCount
    (near_eleven_small_of_ordered_gap h hS hm4 he4 hb hCore hc hcD he382 hOrdered hCount)


theorem near_ten_small_with_ninth_gap {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11)
    (hCheck : squareProfileCheck b c = true) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    T.card ≤ 14 → ∃ U ⊆ T, U.card = 10 ∧ (∀ p ∈ U, p < 10 ^ 39) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 840 ∧ (∏ p ∈ U, p) ≤ 10 ^ 265 ∧
      (1 : ℚ) / 2 ^ 232 < 2 - (∏ p ∈ C ∪ U, W p) :=
  near_ten_small_with_ninth_gap_of_ordered_gap h hS hm4 he4 hb hCore hc hcD he382
    (near_ordered_ninth_gap_of_profile_check hCheck)

theorem near_eleven_small_of_profile_check {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11)
    (hCheck : squareProfileCheck b c = true) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → ∃ V ⊆ T, V.card = 11 ∧ (∀ p ∈ V, p < 10 ^ 72) ∧
      (∑ p ∈ V, padicValNat 2 (p + 1)) ≤ 1083 ∧ (∏ p ∈ V, p) ≤ 10 ^ 337 :=
  near_eleven_small_of_ordered_gap h hS hm4 he4 hb hCore hc hcD he382
    (near_ordered_ninth_gap_of_profile_check hCheck)

theorem near_fourteen_impossible_of_profile_check {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11)
    (hCheck : squareProfileCheck b c = true) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 14 → False :=
  near_fourteen_impossible_of_ordered_gap h hS hm4 he4 hb hCore hc hcD he382
    (near_ordered_ninth_gap_of_profile_check hCheck)

end OMA.Erdos1052Z11NearFourteenElevenSmall
