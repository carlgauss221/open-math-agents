import Erdos1052Z11SixLargePrefixWeightCaps
import Erdos1052Z11NearSevenSmallExteriorProduct
import Erdos1052Z11ExcludeNearExactTen
import Erdos1052Z11AbundanceTailWithFourLarge
import Erdos1052Z11Core45ElevenExponentCases
import Erdos1052Z11LargeNonseedAtFourteen
import Erdos1052Z11NearGroupedSixthSuccessorShapes
import Erdos1052Z11NearExactTwelveSeventhThresholds
import Erdos1052Z11NearExactTwelveSixthSuccessorShapes
import Erdos1052Z11NearExactTwelveSixthCandidateCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixLargeSevenSmallWeight

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFifthCandidateCases (near_fifth_exterior_cases)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes
  (near_first_candidate_floor near_grouped_sixth_successor_shape)
open OMA.Erdos1052Z11NearExactTwelveFifthThresholds (near_exact_twelve_fifth_threshold)
open OMA.Erdos1052Z11NearExactTwelveSeventhThresholds (near_exact_twelve_seventh_threshold)
open OMA.Erdos1052Z11NearExactTwelveSixthSuccessorShapes (near_exact_twelve_sixth_successor_shape)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases (nearExactTenSixthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (sixth_candidate_memberships_of_cut)
open OMA.Erdos1052Z11NearFourBounds (threshold_lt_of_balance)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList beforeSixthTable)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearGroupedCountCuts (minimum_lt_grouped_count_cutoff)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (close_prime_bounds)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open private W from Erdos1052Z11Without240283
open private lt_next from Erdos1052Z11ExcludeNearExactSix
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private abundance_tail_le_pow_of_grouped_weights from Erdos1052Z11AbundanceTailWithFourLarge
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private close_mem_exterior near_five_mem_base_tail from Erdos1052Z11NearSevenSmallExteriorProduct
open private first_five_covered from Erdos1052Z11ExcludeNearExactTen
open private remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts
open private sum_weights_le_of_catalog_excess near_catalog_excess from Erdos1052Z11SixLargePrefixWeightCaps
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1024

private theorem five_followers_weight_le_353 {b c : ℕ} {V : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hCard : V.card = 5)
    (hMem : ∀ p ∈ V, p ∈ beforeSixthTable b c) :
    (∑ p ∈ V, padicValNat 2 (p + 1)) ≤ 353 := by
  have hCons : ((c :: beforeSixthList b c).map (fun p => padicValNat 2 (p + 1) - 49)).sum ≤ 108 := by
    rw [near_catalog_excess hb hc]
    split <;> decide
  change (padicValNat 2 (c + 1) - 49) +
    ((beforeSixthList b c).map (fun p => padicValNat 2 (p + 1) - 49)).sum ≤ 108 at hCons
  have hExcess : ((beforeSixthList b c).map (fun p => padicValNat 2 (p + 1) - 49)).sum ≤ 108 := by
    omega
  have hWeight := sum_weights_le_of_catalog_excess (base := 49) (extra := 108)
    (fun p hp => List.mem_toFinset.mp (hMem p hp)) hExcess
  simpa only [hCard] using hWeight

/-- The two successor forms of the sixth minimum after the close prime. -/
def NearSixthCataloguedSuccessor (b c u : ℕ) : Prop :=
  (∃ v j : ℕ, ∃ F : Finset ℕ, 1 ≤ v ∧ j ≤ 27 ∧ F ⊆ availableFactors b c ∧
    F.card ≤ 3 ∧ u + 1 = 2 ^ v * 11 ^ j * ∏ d ∈ F, d) ∨
  (∃ v j d : ℕ, 1 ≤ v ∧ j ≤ 8 ∧ d ∈ beforeSixthTable b c ∧
    u + 1 = 2 ^ v * 11 ^ j * d)

/-- The seven-prime prefix gives catalogued successor forms and a bound
on the threshold of its abundance product. -/
theorem core45_near_six_large_seven_small_weight_with_catalog_and_ratio {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → ∃ A ⊆ S, A.card = 7 ∧
      (∀ p ∈ A, p < (2 : ℕ) ^ 96) ∧ (∑ p ∈ A, padicValNat 2 (p + 1)) ≤ 478 ∧
      (∀ p ∈ A, (p = c ∨ p ∈ beforeSixthTable b c) ∨
        (58922351164924629223 ≤ p ∧ NearSixthCataloguedSuccessor b c p)) ∧ c ∈ A ∧
      ∃ R : ℕ × ℕ, 0 < R.2 ∧
        (∏ p ∈ coreWith2179742219647188991 b ∪ A, W p) = (R.1 : ℚ) / R.2 ∧
        lowerThreshold R ≤ 17 * 10 ^ 28 := by
  intro P T S G hCount hG
  let C := coreWith2179742219647188991 b
  let D := insert c C
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hcT : c ∈ T := close_mem_exterior h hb hc hcD
  obtain ⟨hcP, hcOut⟩ := Finset.mem_sdiff.mp hcT
  have hDP : D ⊆ P := Finset.insert_subset hcP hCP
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, _, htHi, hpMin, _, _, _, htMin⟩ := near_fifth_exterior_cases h hS hm4 he4 hb hCore hc hcD
  let xs : List ℕ := [p, q, r, s, t]
  let V := xs.toFinset
  let D5 := D ∪ V
  let R := nearPrefixProducts b c xs
  let L := remainingCountCutoff 9 R
  have hOuter : ∀ x ∈ xs, x ∈ P \ D := near_five_mem_base_tail hp hq hr hs ht
  have hVP : V ⊆ P := fun x hx => (Finset.mem_sdiff.mp (hOuter x (List.mem_toFinset.mp hx))).1
  have hD5P : D5 ⊆ P := Finset.union_subset hDP hVP
  have hOrder : xs.Pairwise (· < ·) := by simp [xs]; omega
  have hNodup := hOrder.imp ne_of_lt
  have hVCard : V.card = 5 := List.toFinset_card_of_nodup hNodup
  have hDisj : Disjoint D V := Finset.disjoint_left.mpr fun x hxD hxV =>
    (Finset.mem_sdiff.mp (hOuter x (List.mem_toFinset.mp hxV))).2 hxD
  have hDCard : D.card = C.card + 1 := Finset.card_insert_of_notMem hcOut
  have hD5Card : D5.card = C.card + 6 := by
    change (D ∪ V).card = _
    rw [Finset.card_union_of_disjoint hDisj, hDCard, hVCard]
  have hTailCount : (P \ D5).card + 6 = T.card := by
    have hWhole := Finset.card_sdiff_add_card_eq_card hCP
    have hTail := Finset.card_sdiff_add_card_eq_card hD5P
    change T.card + C.card = P.card at hWhole
    omega
  have hNE : (P \ D5).Nonempty := by
    have hLower : 14 ≤ T.card := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).1
    exact Finset.card_pos.mp (by omega)
  let u := (P \ D5).min' hNE
  have hu : u ∈ P \ D5 := (P \ D5).min'_mem hNE
  have huMin (x : ℕ) (hx : x ∈ P \ D5) : u ≤ x := (P \ D5).min'_le x hx
  have hVHi (x : ℕ) (hx : x ∈ V) : x < 22 * 10 ^ 26 := by
    have hxList := List.mem_toFinset.mp hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hxList
    rcases hxList with rfl | rfl | rfl | rfl | rfl <;> omega
  have hcHi : c < (2 : ℕ) ^ 96 := (close_prime_bounds hc).2.1.trans_lt (by decide +kernel)
  have hVShort (x : ℕ) (hx : x ∈ V) : x < (2 : ℕ) ^ 96 :=
    (hVHi x hx).trans (by decide +kernel)
  have hGSub : G ⊆ P \ D5 := by
    intro x hx
    obtain ⟨hxT, hxBig⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hxT
    refine Finset.mem_sdiff.mpr ⟨hxP, ?_⟩
    intro hxD5
    rcases Finset.mem_union.mp hxD5 with hxD | hxV
    · rcases Finset.mem_insert.mp hxD with rfl | hxC'
      · exact ((hcHi.trans_le (by decide : (2 : ℕ) ^ 96 ≤ 10 ^ 45)).le.not_gt hxBig)
      · exact hxC hxC'
    · exact ((hVShort x hxV).trans_le (by decide : (2 : ℕ) ^ 96 ≤ 10 ^ 45)).le.not_gt hxBig
  have hThreshold : lowerThreshold R ≤ 8 * 10 ^ 27 :=
    near_exact_twelve_fifth_threshold hb hc hpList hqList hrList hsList htList
  have hLPos : 0 < L := by unfold L remainingCountCutoff; omega
  have hLHi : L < (2 : ℕ) ^ 96 :=
    (remaining_count_cutoff_mono (k := 9) hThreshold).trans_lt (by decide +kernel)
  have hTail (hFloor : ∀ x ∈ P \ D5, L ≤ x) : (∏ x ∈ P \ D5, W x) ≤ W L ^ 9 := by
    refine abundance_tail_le_pow_of_grouped_weights hGSub (by omega)
      (fun x hx => (Finset.mem_filter.mp hx).2.le) (by decide) hLPos hFloor ?_
    rw [hG]
    exact (by decide +kernel : W (10 ^ 45) ^ 6 ≤ W (2 ^ 96)).trans
      (weight_antitone_of_pos hLPos hLHi.le)
  obtain ⟨hDen, hWeights⟩ := near_prefix_products_data hP hb hc hDP hNodup hOuter
  change 0 < R.2 at hDen
  change (∏ x ∈ D5, W x) = (R.1 : ℚ) / R.2 at hWeights
  have hm := (near_count_of_balance hP hBalance hm4 he4 hb hCP hc hcP).2
  have he := (seed_exponents_ge hP hBalance hm4 he4 hb hCP).2
  have huCut : u < L := minimum_lt_grouped_count_cutoff hP hBalance hm he hD5P
    (by decide) (by decide) hu huMin hDen hWeights (hThreshold.trans (by decide)) hTail
  have huWeight : padicValNat 2 (u + 1) ≤ 95 := binary_weight_le_of_bound huCut hLHi
  have huShort := huCut.trans hLHi
  have hcWeight : padicValNat 2 (c + 1) = 30 := (close_prime_bounds hc).2.2.1
  have hVCat (x : ℕ) (hx : x ∈ V) : x ∈ beforeSixthTable b c := by
    apply first_five_covered hb hc hpList hqList hrList hsList htList
    simpa [V, xs] using hx
  have hVWeight : (∑ x ∈ V, padicValNat 2 (x + 1)) ≤ 353 :=
    five_followers_weight_le_353 hb hc hVCard hVCat
  have hpLo := near_first_candidate_floor hb hc hpList
  have hVFloor (x : ℕ) (hx : x ∈ V) : 58922351164924629223 ≤ x := by
    have hxList := List.mem_toFinset.mp hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hxList
    rcases hxList with rfl | rfl | rfl | rfl | rfl <;> omega
  have huOuter : u ∈ P \ D := Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp hu).1, fun huD => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left V huD)⟩
  have huLo : 58922351164924629223 ≤ u := hpLo.trans (hpMin u huOuter)
  have hVOuter : V ⊆ P \ D := fun x hx => hOuter x (List.mem_toFinset.mp hx)
  have huHi29 : u < (10 : ℕ) ^ 29 := huShort.trans (by decide +kernel)
  have huShape : NearSixthCataloguedSuccessor b c u := by
    rcases near_grouped_sixth_successor_shape hP hBalance hm4 he4 hb hc hDP hVOuter hVFloor
        hu huMin huHi29 with hCoreShape | ⟨v, j, d, hv, hj, hd, hEq⟩
    · exact Or.inl hCoreShape
    · exact Or.inr ⟨v, j, d, hv, hj, hVCat d hd, hEq⟩
  have hSmall (x : ℕ) (hx : x ∈ T) (hxHi : x < (2 : ℕ) ^ 96) : x ∈ S :=
    Finset.mem_filter.mpr ⟨hx, hxHi.le.trans (by decide +kernel)⟩
  have hcNotV : c ∉ V := fun hcV => (Finset.disjoint_left.mp hDisj) (Finset.mem_insert_self c C) hcV
  have hFront : insert c V ⊆ D5 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxEq | hxV
    · rw [hxEq]
      exact Finset.mem_union_left V (Finset.mem_insert_self c C)
    · exact Finset.mem_union_right D hxV
  have hCD5 : C ⊆ D5 := (Finset.subset_insert c C).trans Finset.subset_union_left
  have huT : u ∈ T := Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp hu).1, fun huC => (Finset.mem_sdiff.mp hu).2 (hCD5 huC)⟩
  have huNot : u ∉ insert c V := fun hu' => (Finset.mem_sdiff.mp hu).2 (hFront hu')
  have hVS : V ⊆ S := fun x hx => hSmall x
    (Finset.mem_sdiff.mpr ⟨hVP hx, fun hxC =>
      (Finset.mem_sdiff.mp (hOuter x (List.mem_toFinset.mp hx))).2 (Finset.mem_insert_of_mem hxC)⟩)
    (hVShort x hx)
  have hD5Insert : D5 = insert t (insert s (insert r (insert q (insert p D)))) := by
    ext x
    simp [D5, V, xs, or_left_comm]
  have htu : t < u := lt_next htMin (hD5Insert ▸ hu)
  have huAbove : lowerThreshold R < u :=
    threshold_lt_of_balance hD5P hu (hP u (Finset.mem_sdiff.mp hu).1).1.pos hDen hWeights
      (abundance_eq_of_balance hP hBalance)
  have huOld (huCut4 : u < remainingCountCutoff 4 R) :
      u ∈ nearExactTenSixthCandidates b c p q r s t := by
    have hCutLe : remainingCountCutoff 4 R ≤ remainingCountCutoff 6 R :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide : 4 ≤ 6)) 1
    have huCut6 := huCut4.trans_le hCutLe
    have huAbs : u < 481 * 10 ^ 26 :=
      (huCut6.trans_le (remaining_count_cutoff_mono (k := 6) hThreshold)).trans
        (by decide : 6 * (8 * 10 ^ 27 + 2) + 1 < 481 * 10 ^ 26)
    have hFloor41000 (x : ℕ) (hx : x ∈ V) : 41000000000000000000 ≤ x :=
      (by decide : 41000000000000000000 ≤ 58922351164924629223).trans (hVFloor x hx)
    have hShape := near_exact_twelve_sixth_successor_shape hP hBalance hm4 he4 hb hc
      hDP hVOuter hFloor41000 hu huMin huAbs
    exact (sixth_candidate_memberships_of_cut h hS hm4 he4 hb hCore hc hcD
      hpq hqr hrs hst htu hp hq hr hs ht (hD5Insert ▸ hu) hpMin (hD5Insert ▸ huMin)
      hThreshold huAbove huCut6 huAbs hShape).2 huCut4
  let ys := xs ++ [u]
  have hThreshold6 : lowerThreshold (nearPrefixProducts b c ys) ≤ 17 * 10 ^ 28 :=
    near_exact_twelve_seventh_threshold hb hc hpList hqList hrList hsList htList htu huOld
  have hNodup6 : ys.Nodup := by
    simp [ys, xs]
    omega
  have hOuter6 (x : ℕ) (hx : x ∈ ys) : x ∈ P \ D := by
    rcases List.mem_append.mp hx with hxOld | hxLast
    · exact hOuter x hxOld
    · obtain rfl := List.mem_singleton.mp hxLast
      exact huOuter
  obtain ⟨hDen6, hWeights6⟩ := near_prefix_products_data hP hb hc hDP hNodup6 hOuter6
  have hCoreUnion : D ∪ ys.toFinset = C ∪ insert u (insert c V) := by
    ext x
    simp [D, ys, V, List.toFinset_append, or_assoc, or_comm]
  refine ⟨insert u (insert c V), Finset.insert_subset (hSmall u huT huShort)
    (Finset.insert_subset (hSmall c hcT hcHi) hVS), ?_, ?_, ?_, ?_,
    Finset.mem_insert_of_mem (Finset.mem_insert_self c V), nearPrefixProducts b c ys,
    hDen6, hCoreUnion ▸ hWeights6, hThreshold6⟩
  · rw [Finset.card_insert_of_notMem huNot, Finset.card_insert_of_notMem hcNotV, hVCard]
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact huShort
    · rcases Finset.mem_insert.mp hx with rfl | hxV
      · exact hcHi
      · exact hVShort x hxV
  · rw [Finset.sum_insert huNot, Finset.sum_insert hcNotV, hcWeight]
    omega
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inr ⟨huLo, huShape⟩
    · exact Or.inl ((Finset.mem_insert.mp hx).imp_right (hVCat x))

/-- The seven-prime weight bound also gives a catalogued form for each member. -/
theorem core45_near_six_large_seven_small_weight_with_catalog {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → ∃ A ⊆ S, A.card = 7 ∧
      (∀ p ∈ A, p < (2 : ℕ) ^ 96) ∧ (∑ p ∈ A, padicValNat 2 (p + 1)) ≤ 478 ∧
      (∀ p ∈ A, (p = c ∨ p ∈ beforeSixthTable b c) ∨
        (58922351164924629223 ≤ p ∧ NearSixthCataloguedSuccessor b c p)) := by
  intro P T S G hCount hG
  obtain ⟨A, hAS, hCard, hHi, hWeight, hCat, _, _⟩ :=
    core45_near_six_large_seven_small_weight_with_catalog_and_ratio h hS hm4 he4 hb hCore hc hcD hCount hG
  exact ⟨A, hAS, hCard, hHi, hWeight, hCat⟩

/-- Six large exteriors give a seven-prime close-profile prefix below
`2^96`, with binary successor weight at most 478. -/
theorem core45_near_six_large_seven_small_weight_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → ∃ A ⊆ S, A.card = 7 ∧
      (∀ p ∈ A, p < (2 : ℕ) ^ 96) ∧ (∑ p ∈ A, padicValNat 2 (p + 1)) ≤ 478 := by
  intro P T S G hCount hG
  obtain ⟨A, hAS, hCard, hHi, hWeight, _⟩ :=
    core45_near_six_large_seven_small_weight_with_catalog h hS hm4 he4 hb hCore hc hcD hCount hG
  exact ⟨A, hAS, hCard, hHi, hWeight⟩

#print axioms core45_near_six_large_seven_small_weight_with_catalog_and_ratio
#print axioms core45_near_six_large_seven_small_weight_with_catalog
#print axioms core45_near_six_large_seven_small_weight_at_twenty

end OMA.Erdos1052Z11NearSixLargeSevenSmallWeight
