import Erdos1052Z11NearSixteenShortProductObstruction
import Erdos1052Z11NearSixteenNinthCut
import Erdos1052Z11ForcedThresholdOfSmallGap
import Erdos1052Z11NearLargeTailRawGap
import Erdos1052Z11SeparatedSuccessorSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenForcedEleventh

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixteenShortProductObstruction (core45_near_eleven_prefix_with_large_tail)
open OMA.Erdos1052Z11NearSixteenRelativeSeedBound (core45_near_sixteen_eleven_ge_838)
open OMA.Erdos1052Z11NearSixteenLowHalfIndices (nearRefinedLowBinarySurvivors core45_near_sixteen_refined_low_half_indices)
open OMA.Erdos1052Z11NearSixteenTailCap (near_sixteen_tail_cap)
open OMA.Erdos1052Z11NearSixteenNinthCut (near_sixteen_ninth_cut)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearFourBounds (threshold_lt_of_balance)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11ForcedThresholdOfSmallGap (exterior_eq_threshold_succ_of_gap)
open OMA.Erdos1052Z11NearLargeTailRawGap (core45_large_tail_raw_gap)
open OMA.Erdos1052Z11SeparatedSuccessorSupport
  (successor_prime_factors_in_prefix successor_prime_square_not_dvd)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open private prefix_weight_lt_two from Erdos1052Z11NearFourBounds
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private W weight_one from Erdos1052Z11Without240283

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

/-- After the close prime and nine other short exterior primes, the next
exterior is fixed by the rational product of the prefix. -/
theorem core45_near_forced_eleventh_of_small_nine {n b c : ℕ} {xs : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (hLen : xs.length = 9) (hDistinct : xs.Nodup) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let D := insert c C ∪ xs.toFinset
    (P \ C).card ≤ 16 → (∀ p ∈ xs, p ∈ P \ insert c C) → (∀ p ∈ xs, p < 10 ^ 39) →
      ∃ x ∈ P \ D, x < 10 ^ 72 ∧ x = lowerThreshold (nearPrefixProducts b c xs) + 1 ∧
        (∀ p ∈ P \ D, x ≤ p) ∧ (∀ p ∈ P \ insert x D, 10 ^ 431 < p) ∧
        (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ x + 1 → q ∈ D ∧ ¬ q ^ 2 ∣ x + 1) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let C' := insert c C
  let T := P \ C
  let V := insert c xs.toFinset
  let D := C' ∪ xs.toFinset
  let R := nearPrefixProducts b c xs
  let m := padicValNat 2 n
  let e := n.factorization 11
  change T.card ≤ 16 → _
  intro hCount hOuter hSmall
  have heLo : 838 ≤ e := core45_near_sixteen_eleven_ge_838 h hS hm4 he4 hb hCore hc hcD hCount
  have he382 : 382 ≤ e := by omega
  have hC'P : C' ⊆ P := (near_sixteen_tail_cap h hS hm4 he4 hb hCore hc hcD he382 hCount).1
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  have hBal := abundance_eq_of_balance hP E
  obtain ⟨U, hU, hUCard, hUSmall, _, _, hLarge⟩ :=
    core45_near_eleven_prefix_with_large_tail h hS hm4 he4 hb hCore hc hcD hCount
  have hcT : c ∈ T := Finset.mem_sdiff.mpr ⟨hC'P (Finset.mem_insert_self c C), (near_core_data hb hc).1⟩
  have hcNot : c ∉ xs.toFinset := by
    intro hIn
    exact (Finset.mem_sdiff.mp (hOuter c (List.mem_toFinset.mp hIn))).2 (Finset.mem_insert_self c C)
  have hVT : V ⊆ T := Finset.insert_subset hcT fun p hp => by
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp (hOuter p (List.mem_toFinset.mp hp))
    exact Finset.mem_sdiff.mpr ⟨hpP, fun hpInner => hpC (Finset.mem_insert_of_mem hpInner)⟩
  have hVCard : V.card = 10 := by
    change (insert c xs.toFinset).card = 10
    rw [Finset.card_insert_of_notMem hcNot, List.toFinset_card_of_nodup hDistinct, hLen]
  have hVU : V ⊆ U := by
    intro p hp
    by_contra hn
    have hpHi : p < (10 : ℕ) ^ 431 := by
      rcases Finset.mem_insert.mp hp with heq | hpxs
      · rw [heq]
        exact (by decide +kernel : ∀ c ∈ closePrimes, c < 10 ^ 431) c hc
      · exact (hSmall p (List.mem_toFinset.mp hpxs)).trans_le (by decide +kernel)
    exact hpHi.not_ge (hLarge p (Finset.mem_sdiff.mpr ⟨hVT hp, hn⟩)).le
  have hDiffCard : (U \ V).card = 1 := by
    rw [Finset.card_sdiff_of_subset hVU, hUCard, hVCard]
  obtain ⟨x, hDiff⟩ := Finset.card_eq_one.mp hDiffCard
  have hxOut : x ∈ U \ V := hDiff.symm ▸ Finset.mem_singleton_self x
  obtain ⟨hxU, hxV⟩ := Finset.mem_sdiff.mp hxOut
  have hUShape : insert x V = U := by
    rw [← Finset.singleton_union, ← hDiff, Finset.sdiff_union_of_subset hVU]
  have hFull : insert x D = C ∪ U := by
    rw [← hUShape]
    ext p
    simp only [D, V, C', Finset.mem_insert, Finset.mem_union]
    tauto
  have hRest : P \ insert x D = T \ U := by
    rw [hFull]
    ext p
    simp only [T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hDP : D ⊆ P := Finset.union_subset hC'P
    (fun p hp => (Finset.mem_sdiff.mp (hOuter p (List.mem_toFinset.mp hp))).1)
  have hxOutD : x ∈ P \ D := by
    obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp (hU hxU)
    refine Finset.mem_sdiff.mpr ⟨hxP, ?_⟩
    change x ∉ C' ∪ xs.toFinset
    simp only [C', V, Finset.mem_insert, Finset.mem_union, not_or] at hxV ⊢
    exact ⟨⟨hxV.1, hxC⟩, hxV.2⟩
  obtain ⟨hB, hWeight⟩ := near_prefix_products_data hP hb hc hC'P hDistinct hOuter
  change 0 < R.2 at hB
  change (∏ p ∈ D, W p) = (R.1 : ℚ) / R.2 at hWeight
  have hBQ : (0 : ℚ) < R.2 := by exact_mod_cast hB
  have hOne : (1 : ℚ) ≤ ∏ p ∈ D, W p := Finset.one_le_prod (fun p _ => weight_one p)
  rw [hWeight, le_div_iff₀ hBQ, one_mul] at hOne
  have hA : R.2 ≤ R.1 := by exact_mod_cast hOne
  have hBelow := prefix_weight_lt_two hDP hBal
  rw [hWeight, div_lt_iff₀ hBQ] at hBelow
  have hRatio : R.1 < 2 * R.2 := by exact_mod_cast hBelow
  have hxPos := (hP x (Finset.mem_sdiff.mp hxOutD).1).1.pos
  have hThreshold := threshold_lt_of_balance hDP hxOutD hxPos hB hWeight hBal
  have hTail : (P \ insert x D).card ≤ 5 := by
    rw [hRest, Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 11
  have hFloor (p : ℕ) (hp : p ∈ P \ insert x D) : 10 ^ 431 < p := hLarge p (hRest ▸ hp)
  have hDP' : insert x D ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hxOutD).1 hDP
  have hs := core45_near_sixteen_refined_low_half_indices h hS hm4 he4 hb hCore hc hcD hCount
  have hmLo : 5114 ≤ m := by
    have hLo := (by decide +kernel : ∀ s ∈ nearRefinedLowBinarySurvivors, 2557 ≤ s) _ hs
    change 2557 ≤ m / 2 at hLo
    omega
  have hGap := core45_large_tail_raw_gap hDP' hTail (fun p hp => (hFloor p hp).le) hmLo heLo hBal
  rw [Finset.prod_insert (Finset.mem_sdiff.mp hxOutD).2, hWeight, mul_comm (W x)] at hGap
  have hTight : 2 - ((R.1 : ℚ) / R.2) * W x < 1 / ((10 : ℕ) ^ 72 : ℚ) ^ 2 :=
    hGap.trans (by decide +kernel)
  have hxHi := hUSmall x hxU
  have hEq := exterior_eq_threshold_succ_of_gap hB hA hRatio hxPos hxHi hThreshold hTight
  change x = lowerThreshold (nearPrefixProducts b c xs) + 1 at hEq
  have hMin (p : ℕ) (hp : p ∈ P \ D) : x ≤ p := by
    by_cases hpx : p = x
    · exact hpx.ge
    · have hp' := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1,
          fun hi => (Finset.mem_insert.mp hi).elim hpx (Finset.mem_sdiff.mp hp).2⟩
      exact (hxHi.trans_le (by decide +kernel : (10 : ℕ) ^ 72 ≤ 10 ^ 431)).le.trans (hFloor p hp').le
  have hSupport := successor_prime_factors_in_prefix hP E hxOutD fun p hp =>
    ((Nat.succ_le_of_lt hxHi).trans (by decide +kernel : (10 : ℕ) ^ 72 ≤ 10 ^ 431)).trans_lt (hFloor p hp)
  refine ⟨x, hxOutD, hxHi, hEq, hMin, hFloor, fun q hq hq2 hq11 hDiv => ?_⟩
  exact ⟨hSupport q hq hq2 hq11 hDiv,
    successor_prime_square_not_dvd hP E (Finset.mem_sdiff.mp hxOutD).1 hq hq2 hq11⟩

/-- The bounded nine-prime window provides the prefix on n itself. -/
theorem core45_near_sixteen_forced_eleventh {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    (P \ C).card ≤ 16 → ∃ (xs : List ℕ) (x : ℕ),
      let D := insert c C ∪ xs.toFinset
      xs.length = 9 ∧ xs.Pairwise (· < ·) ∧ (∀ p ∈ xs, p ∈ P \ insert c C ∧ p < x) ∧
        x ∈ P \ D ∧ x < 10 ^ 72 ∧ x = lowerThreshold (nearPrefixProducts b c xs) + 1 ∧
        (∀ p ∈ P \ D, x ≤ p) ∧ (∀ p ∈ P \ insert x D, 10 ^ 431 < p) ∧
        (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ x + 1 → q ∈ D ∧ ¬ q ^ 2 ∣ x + 1) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C' := insert c (coreWith2179742219647188991 b)
  dsimp only
  intro hCount
  have he := core45_near_sixteen_eleven_ge_838 h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨p,q,r,s,t,u,v,w,z,hOuter,hOrder,_,hzMin,_,hp,hq,hr,hs,ht,hu,hv,hw,_,hz,_⟩ :=
    near_sixteen_ninth_cut h hS hm4 he4 hb hCore hc hcD (by omega) hCount
  let ys : List ℕ := [p,q,r,s,t,u,v,w]
  let xs := ys ++ [z]
  change xs.Pairwise (· < ·) at hOrder
  have hLen : xs.length = 9 := rfl
  have hSmall (a : ℕ) (ha : a ∈ xs) : a < 10 ^ 39 := by
    change a ∈ ([p,q,r,s,t,u,v,w,z] : List ℕ) at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨x, hx, hxHi, hEq, hMin, hTail, hSupport⟩ :=
    core45_near_forced_eleventh_of_small_nine (xs := xs) h hS hm4 he4 hb hCore hc hcD
      hLen (hOrder.imp ne_of_lt) hCount hOuter hSmall
  have hOld : ys.toFinset ⊆ xs.toFinset := by
    intro a ha
    exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp ha))
  have hxOld : x ∈ P \ (C' ∪ ys.toFinset) := Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp hx).1, fun hxIn => (Finset.mem_sdiff.mp hx).2
      ((Finset.union_subset Finset.subset_union_left (hOld.trans Finset.subset_union_right)) hxIn)⟩
  have hzNot : x ≠ z := by
    intro hEq'
    apply (Finset.mem_sdiff.mp hx).2
    rw [hEq']
    exact Finset.mem_union_right C' (List.mem_toFinset.mpr (List.mem_append_right ys (by simp)))
  have hzx : z < x := lt_of_le_of_ne (hzMin x hxOld) hzNot.symm
  have hEarlier (a : ℕ) (ha : a ∈ xs) : a ∈ P \ C' ∧ a < x := by
    refine ⟨hOuter a ha, ?_⟩
    rcases List.mem_append.mp ha with haOld | haLast
    · have hAll := (List.pairwise_append.mp hOrder).2.2
      exact (hAll a haOld z (by simp)).trans hzx
    · simpa only [List.mem_singleton.mp haLast] using hzx
  exact ⟨xs, x, hLen, hOrder, hEarlier, hx, hxHi, hEq, hMin, hTail, hSupport⟩

#print axioms core45_near_forced_eleventh_of_small_nine
#print axioms core45_near_sixteen_forced_eleventh

end OMA.Erdos1052Z11NearSixteenForcedEleventh
