import Erdos1052Z11ShortNinthExterior
import Erdos1052Z11TwelveEighthCandidates
import Erdos1052Z11NinthSourceShapeOnTwelve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11RefinedFarNineWithTailCap

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthCoreSieve (sixthCoreFloor sixthCoreCandidates)
open OMA.Erdos1052Z11SixthSourceSieve (sixthSourcePairs)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhSourceSieve (seventhSourcePairs)
open OMA.Erdos1052Z11SeventhCoreMultiplier (shape_in_seventh_multipliers)
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreFloor seventhCoreCandidates seventh_core_cases)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11EighthSourceSieve (eighthSourcePairs)
open OMA.Erdos1052Z11ShortNinthExterior (far_ninth_short_minimum)
open OMA.Erdos1052Z11TenEighthCandidates (tenEighthCandidates ten_eighth_candidates_of_support)
open OMA.Erdos1052Z11TwelveEighthCandidates (twelveEighthCandidates)
open OMA.Erdos1052Z11NinthSourceShapeOnTwelve (ninth_source_shape_on_twelve)
open OMA.Erdos1052Z11FifthExteriorAfterCore45 (four_prefix_weighted_gap)
open OMA.Erdos1052Z11SixthExteriorAfterCore45 (five_prefix_weighted_gap)
open OMA.Erdos1052Z11SeventhExteriorAfterCore45 (six_prefix_weighted_gap)
open OMA.Erdos1052Z11EighthExteriorAfterCore45 (seven_prefix_weighted_gap)
open OMA.Erdos1052Z11NinthExteriorAfterCore45 (eight_prefix_weighted_gap)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance seedRatio seedRatio_le)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private W weight_one from Erdos1052Z11Without240283
open private far_floor from Erdos1052Z11SuppliesFirstShape
open private seventh_floor from Erdos1052Z11TenEighthCandidates
open private candidateTable from Erdos1052Z11SeventhCoreSieve
open private pairTable from Erdos1052Z11EighthSourceSieve

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

private theorem min_lt_of_tail_cap {m e L x : ℕ} {P D : Finset ℕ} {G B : ℚ}
    (hm : 382 ≤ m) (he : 78 ≤ e) (hD : D ⊆ P)
    (hMin : ∀ y ∈ P \ D, x ≤ y) (hGap : seedRatio 382 78 * (∏ p ∈ D, W p) ≤ G)
    (hAbundance : seedRatio m e * (∏ p ∈ P, W p) = 2)
    (hTailBound : (∀ y ∈ P \ D, L ≤ y) → (∏ y ∈ P \ D, W y) ≤ B)
    (hG : 0 ≤ G) (hNumeric : G * B < 2) : x < L := by
  by_contra hNot
  have hFloor := Nat.le_of_not_gt hNot
  have hW (y : ℕ) : 0 ≤ W y := zero_le_one.trans (weight_one y)
  have hBase := (mul_le_mul_of_nonneg_right (seedRatio_le hm he)
    (Finset.prod_nonneg (fun y _ => hW y))).trans hGap
  have hTail := hTailBound (fun y hy => hFloor.trans (hMin y hy))
  have hSplit : seedRatio m e * (∏ p ∈ D, W p) * (∏ p ∈ P \ D, W p) = 2 := by
    rw [mul_assoc, mul_comm (∏ p ∈ D, W p), Finset.prod_sdiff hD, hAbundance]
  have hLess := (mul_le_mul hBase hTail (Finset.prod_nonneg (fun y _ => hW y)) hG).trans_lt hNumeric
  exact hLess.ne hSplit

-- The eighth-prime candidate sets omit the interval needed to absorb the correction.
private theorem eighth_catalog_gap (b : ℕ) :
    ∀ w ∈ seventhCoreCandidates b ∪ (eighthSourcePairs b).image Prod.snd,
      w < 10 ^ 27 ∨ 10 ^ 27 + 10 ^ 16 ≤ w := by
  intro w hw
  rcases Finset.mem_union.mp hw with hwCore | hwSource
  · obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hwCore)
    have hCheck : candidateTable.all
        (fun row => decide (row.1 < 10 ^ 27 ∨ 10 ^ 27 + 10 ^ 16 ≤ row.1)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hCheck row (List.mem_filter.mp hRow).1)
  · obtain ⟨row, hRow, rfl⟩ := Finset.mem_image.mp hwSource
    have hCheck : pairTable.all
        (fun row => decide (row.2 < 10 ^ 27 ∨ 10 ^ 27 + 10 ^ 16 ≤ row.2)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hCheck row
      (List.mem_toFinset.mp (Finset.mem_filter.mp hRow).1))

/-- A corrected bound on the remaining prime weights sharpens the fifth through ninth
exterior minima. -/
private theorem refined_far_nine_of_short_tail_cap_with_correction {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    (∀ (D : Finset ℕ) (j L : ℕ), j ≤ 9 → D ⊆ P → D.card = C.card + j →
      (∀ p ∈ D \ C, p < 10 ^ 39) → 0 < L → L ≤ 10 ^ 30 →
      (∀ p ∈ P \ D, L ≤ p) → (∏ p ∈ P \ D, W p) ≤ W L ^ (12 - j) * ((1 : ℚ) + 1 / 10 ^ 38)) →
    ∃ p ∈ P \ C,
      ∃ q ∈ P \ insert p (C),
      ∃ r ∈ P \ insert q (insert p (C)),
      ∃ s ∈ P \ insert r (insert q (insert p (C))),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p (C)))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p (C))))),
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p (C)))))),
      ∃ w ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p (C))))))),
      ∃ y ∈ P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C)))))))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ v ∈ seventhCandidates b ∧ w ∈ twelveEighthCandidates b ∧
      fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧ seventhCoreFloor b ≤ u ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < y ∧
      t < 134000000000000000000000 ∧ u < 2340000000000000000000000 ∧
      v < 134000000000000000000000000 ∧ w < 1000000000000000000000000000 ∧ y < 13400000000000000000000000000 ∧
      (∀ a ∈ P \ C, p ≤ a) ∧
      (∀ a ∈ P \ insert p (C), q ≤ a) ∧
      (∀ a ∈ P \ insert q (insert p (C)), r ≤ a) ∧
      (∀ a ∈ P \ insert r (insert q (insert p (C))), s ≤ a) ∧
      (∀ a ∈ P \ insert s (insert r (insert q (insert p (C)))), t ≤ a) ∧
      (∀ a ∈ P \ insert t (insert s (insert r (insert q (insert p (C))))), u ≤ a) ∧
      (∀ a ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p (C)))))), v ≤ a) ∧
      (∀ a ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p (C))))))), w ≤ a) ∧
      (∀ a ∈ P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C)))))))), y ≤ a) ∧
      (w ∈ seventhCoreCandidates b ∨ ∃ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), (d, w) ∈ eighthSourcePairs b) ∧
      (∀ d ∈ ({p, q, r, s, t, u, v, w} : Finset ℕ), d ∣ y + 1 →
        ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 27 ∧ j ≤ 7 ∧ y + 1 = 2 ^ a * 11 ^ j * d) ∧
      (∀ d ∈ ({p, q, r, s, t, u, v, w} : Finset ℕ), ∀ e ∈ ({p, q, r, s, t, u, v, w} : Finset ℕ), d ∣ y + 1 → e ∣ y + 1 → d = e) ∧
      ((∀ d ∈ ({p, q, r, s, t, u, v, w} : Finset ℕ), ¬ d ∣ y + 1) →
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ y + 1 → d ∈ C) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  change (∀ (D : Finset ℕ) (j L : ℕ), j ≤ 9 → D ⊆ P → D.card = C.card + j →
    (∀ p ∈ D \ C, p < 10 ^ 39) → 0 < L → L ≤ 10 ^ 30 →
    (∀ p ∈ P \ D, L ≤ p) → (∏ p ∈ P \ D, W p) ≤ W L ^ (12 - j) * ((1 : ℚ) + 1 / 10 ^ 38)) → _
  intro hTail
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy, hPair, hrList, hsList, htList,
    huList, hvList, hsFloor, htFloor, huFloor, hpq, hqr, hrs, hst, htu, huv, hvw, hwy, _, _, _, hyBroad,
    hFirst, hSecond, hThird, hFourth, hFifth, hSixth, hSeventh, hEighth, hNinth, _,
    _, _, huSource, _, _, huCoreList, _, hvSource, _, _, hvCoreList, _, hwSource, _, hwCore, hySupport⟩ :=
    far_ninth_short_minimum h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨htP, htOut⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨huP, huOut⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hvP, hvOut⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hwP, hwOut⟩ := Finset.mem_sdiff.mp hw
  obtain ⟨hyP, _⟩ := Finset.mem_sdiff.mp hy
  let D4 := insert s (insert r (insert q (insert p (C))))
  let D5 := insert t D4
  let D6 := insert u D5
  let D7 := insert v D6
  let D8 := insert w D7
  have hD4P : D4 ⊆ P :=
    Finset.insert_subset hsP (Finset.insert_subset hrP (Finset.insert_subset hqP (Finset.insert_subset hpP hCoreP)))
  have hD4card : D4.card = C.card + 4 := by
    dsimp only [D4]
    rw [Finset.card_insert_of_notMem hsOut, Finset.card_insert_of_notMem hrOut,
      Finset.card_insert_of_notMem hqOut, Finset.card_insert_of_notMem hpOut]
  have hD5P : D5 ⊆ P := Finset.insert_subset htP hD4P
  have hD5card : D5.card = C.card + 5 := by
    change (insert t D4).card = _
    rw [Finset.card_insert_of_notMem (show t ∉ D4 from htOut), hD4card]
  have hD6P : D6 ⊆ P := Finset.insert_subset huP hD5P
  have hD6card : D6.card = C.card + 6 := by
    change (insert u D5).card = _
    rw [Finset.card_insert_of_notMem (show u ∉ D5 from huOut), hD5card]
  have hD7P : D7 ⊆ P := Finset.insert_subset hvP hD6P
  have hD7card : D7.card = C.card + 7 := by
    change (insert v D6).card = _
    rw [Finset.card_insert_of_notMem (show v ∉ D6 from hvOut), hD6card]
  have hD8P : D8 ⊆ P := Finset.insert_subset hwP hD7P
  have hD8card : D8.card = C.card + 8 := by
    change (insert w D7).card = _
    rw [Finset.card_insert_of_notMem (show w ∉ D7 from hwOut), hD7card]
  have hyHigh : y < (10 : ℕ) ^ 39 := hyBroad.trans (by decide)
  have hwHigh := hwy.trans hyHigh
  have hvHigh := hvw.trans hwHigh
  have huHigh := huv.trans hvHigh
  have htHigh := htu.trans huHigh
  have hsHigh := hst.trans htHigh
  have hrHigh := hrs.trans hsHigh
  have hqHigh := hqr.trans hrHigh
  have hpHigh := hpq.trans hqHigh
  have insert_lt {D : Finset ℕ} {x : ℕ} (hD : ∀ a ∈ D \ C, a < 10 ^ 39)
      (hx : x < 10 ^ 39) : ∀ a ∈ insert x D \ C, a < 10 ^ 39 := by
    intro a ha
    obtain ⟨haD, haC⟩ := Finset.mem_sdiff.mp ha
    rcases Finset.mem_insert.mp haD with rfl | haD
    · exact hx
    · exact hD a (Finset.mem_sdiff.mpr ⟨haD, haC⟩)
  have hCoreHigh : ∀ a ∈ C \ C, a < 10 ^ 39 := by simp
  have hD4High : ∀ a ∈ D4 \ C, a < 10 ^ 39 :=
    insert_lt (insert_lt (insert_lt (insert_lt hCoreHigh hpHigh) hqHigh) hrHigh) hsHigh
  have hD5High := insert_lt hD4High htHigh
  have hD6High := insert_lt hD5High huHigh
  have hD7High := insert_lt hD6High hvHigh
  have hD8High := insert_lt hD7High hwHigh
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCoreP
  have hAbundance := abundance_eq_of_balance hP E
  have hGap4 := four_prefix_weighted_gap hP E hb hCoreP hp hq hr hs hPair hrList hsList hpq hqr hrs
  have hGap5 := five_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hPair hrList hsList htList hsFloor hpq hqr hrs hst
  have hGap6 := six_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hu hPair hrList hsList htList huList
    hsFloor hpq hqr hrs hst htu
  have huEligible : u ∈ sixthCoreCandidates b ∨
      ∃ d ∈ ({p, q, r, s, t} : Finset ℕ), (d, u) ∈ sixthSourcePairs b := by
    by_cases hSup : ∃ d ∈ ({p, q, r, s, t} : Finset ℕ), d ∣ u + 1
    · obtain ⟨d, hd, hDiv⟩ := hSup
      exact Or.inr ⟨d, hd, (huSource d hd hDiv).1⟩
    · exact Or.inl (huCoreList fun d hd hDiv => hSup ⟨d, hd, hDiv⟩)
  have hvEligible : v ∈ seventhCoreCandidates b ∨
      ∃ d ∈ ({p, q, r, s, t, u} : Finset ℕ), (d, v) ∈ seventhSourcePairs b := by
    by_cases hSup : ∃ d ∈ ({p, q, r, s, t, u} : Finset ℕ), d ∣ v + 1
    · obtain ⟨d, hd, hDiv⟩ := hSup
      exact Or.inr ⟨d, hd, (hvSource d hd hDiv).1⟩
    · exact Or.inl (hvCoreList fun d hd hDiv => hSup ⟨d, hd, hDiv⟩)
  have hwData (hwCompact : w < 220000000000000000000000000) : w ∈ tenEighthCandidates b ∧
      (w ∈ seventhCoreCandidates b ∨ ∃ d ∈ ({p,q,r,s,t,u,v} : Finset ℕ), (d,w) ∈ eighthSourcePairs b) :=
    ten_eighth_candidates_of_support hP E hm4 he4 hb hCoreP hwP hwOut hvList huFloor huv hvw
      (hwCompact.trans (by decide)) hwCore (fun d hd hD => (hwSource d hd hD).1)
  have hGap7 := seven_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hu hv hPair hrList hsList
    htList huList hvList hsFloor hpq hqr hrs hst htu huv hvEligible
  have hGap8 := eight_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hu hv hw hPair hrList hsList
    htList huList hvList hsFloor hpq hqr hrs hst htu huv hvw huEligible hvEligible hwData
  have htHi : t < 134000000000000000000000 :=
    min_lt_of_tail_cap hm he hD4P hFifth hGap4 hAbundance
      (hTail D4 4 _ (by decide) hD4P hD4card hD4High (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  have huHi : u < 2340000000000000000000000 :=
    min_lt_of_tail_cap hm he hD5P hSixth hGap5 hAbundance
      (hTail D5 5 _ (by decide) hD5P hD5card hD5High (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  have hvHi : v < 134000000000000000000000000 :=
    min_lt_of_tail_cap hm he hD6P hSeventh hGap6 hAbundance
      (hTail D6 6 _ (by decide) hD6P hD6card hD6High (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  have hwCorrectedHi : w < (10 : ℕ) ^ 27 + 10 ^ 16 :=
    min_lt_of_tail_cap hm he hD7P hEighth hGap7 hAbundance
      (hTail D7 7 _ (by decide) hD7P hD7card hD7High (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  have hyHi : y < 13400000000000000000000000000 :=
    min_lt_of_tail_cap hm he hD8P hNinth hGap8 hAbundance
      (hTail D8 8 _ (by decide) hD8P hD8card hD8High (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  have hwEligible : w ∈ seventhCoreCandidates b ∨
      ∃ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), (d, w) ∈ eighthSourcePairs b := by
    by_cases hSupplied : ∃ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), d ∣ w + 1
    · obtain ⟨d, hd, hDiv⟩ := hSupplied
      exact Or.inr ⟨d, hd, (hwSource d hd hDiv).1⟩
    · have hwOutC : w ∉ C := fun hwC =>
        hwOut (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem hwC)))))))
      have hwHi : w < 1200000000000000000000000000 := hwCorrectedHi.trans (by decide)
      obtain ⟨a, j, d, ha, hd, hEq⟩ := shape_in_seventh_multipliers hP E hm4 he4 hb hCoreP
        hwP hwOutC (hwCore (fun d hd hDiv => hSupplied ⟨d, hd, hDiv⟩)) hwHi
      exact Or.inl (seventh_core_cases hb hd ha hEq (huFloor.trans_lt (huv.trans hvw))
        hwHi (hP w hwP).1)
  have hwCatalog : w ∈ seventhCoreCandidates b ∪ (eighthSourcePairs b).image Prod.snd := by
    obtain hCoreList | ⟨d, _, hPair⟩ := hwEligible
    · exact Finset.mem_union_left _ hCoreList
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(d, w), hPair, rfl⟩)
  have hwHi : w < 1000000000000000000000000000 :=
    (eighth_catalog_gap b w hwCatalog).resolve_right (not_le_of_gt hwCorrectedHi)
  have hwList : w ∈ twelveEighthCandidates b :=
    Finset.mem_filter.mpr ⟨hwCatalog, (seventh_floor hb hvList).trans_lt hvw, hwHi⟩
  let U := ({p,q,r,s,t,u,v,w} : Finset ℕ)
  have hUnion : C ∪ U = D8 := by
    ext a
    simp only [U, D8, D7, D6, D5, D4, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    simp only [or_assoc, or_left_comm, or_comm]
  have hUP : U ⊆ P := fun _ ha => hD8P (hUnion ▸ Finset.mem_union_right C ha)
  obtain ⟨hIndependent, _⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hProduct, _⟩ := Finset.mem_filter.mp hIndependent
  obtain ⟨hpFar, _⟩ := Finset.mem_product.mp hProduct
  have hpFloor := far_floor b hb p hpFar
  have hqFloor := hpFloor.trans hpq.le
  have hrFloor := hqFloor.trans hqr.le
  have hsLower := hrFloor.trans hrs.le
  have htLower := hsLower.trans hst.le
  have huLower := htLower.trans htu.le
  have hvLower := huLower.trans huv.le
  have hwLower := hvLower.trans hvw.le
  have hUFloors : ∀ a ∈ U, 58922351164924629223 ≤ a := by
    intro a ha
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpFloor
    · exact hqFloor
    · exact hrFloor
    · exact hsLower
    · exact htLower
    · exact huLower
    · exact hvLower
    · exact hwLower
  have hyOut' : y ∉ C ∪ U := by
    rw [hUnion]
    exact (Finset.mem_sdiff.mp hy).2
  have hySupport' (d : ℕ) (hdPr : d.Prime) (hd2 : d ≠ 2) (hd11 : d ≠ 11) (hdD : d ∣ y + 1) : d ∈ C ∪ U := by
    rw [hUnion]
    exact hySupport d hdPr hd2 hd11 hdD
  obtain ⟨hySource, hyUnique, hyCore⟩ := ninth_source_shape_on_twelve hP E hm4 he4 hb hCoreP hUP hUFloors
    hyP hyOut' hySupport' hyHi
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy, hPair, hrList,
    hsList, htList, huList, hvList, hwList, hsFloor, htFloor, huFloor, hpq, hqr, hrs, hst, htu, huv,
    hvw, hwy, htHi, huHi, hvHi, hwHi, hyHi, hFirst, hSecond, hThird, hFourth,
    hFifth, hSixth, hSeventh, hEighth, hNinth, hwEligible, hySource, hyUnique, hyCore⟩

/-- A tail cap through nine exterior primes gives the refined prefix bounds. -/
theorem refined_far_nine_of_short_tail_cap {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    (∀ (D : Finset ℕ) (j L : ℕ), j ≤ 9 → D ⊆ P → D.card = C.card + j →
      (∀ p ∈ D \ C, p < 10 ^ 39) → 0 < L → L ≤ 10 ^ 30 →
      (∀ p ∈ P \ D, L ≤ p) → (∏ p ∈ P \ D, W p) ≤ W L ^ (12 - j)) →
    ∃ p ∈ P \ C,
      ∃ q ∈ P \ insert p (C),
      ∃ r ∈ P \ insert q (insert p (C)),
      ∃ s ∈ P \ insert r (insert q (insert p (C))),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p (C)))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p (C))))),
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p (C)))))),
      ∃ w ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p (C))))))),
      ∃ y ∈ P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C)))))))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ v ∈ seventhCandidates b ∧ w ∈ twelveEighthCandidates b ∧
      fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧ seventhCoreFloor b ≤ u ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < y ∧
      t < 134000000000000000000000 ∧ u < 2340000000000000000000000 ∧
      v < 134000000000000000000000000 ∧ w < 1000000000000000000000000000 ∧ y < 13400000000000000000000000000 ∧
      (∀ a ∈ P \ C, p ≤ a) ∧
      (∀ a ∈ P \ insert p (C), q ≤ a) ∧
      (∀ a ∈ P \ insert q (insert p (C)), r ≤ a) ∧
      (∀ a ∈ P \ insert r (insert q (insert p (C))), s ≤ a) ∧
      (∀ a ∈ P \ insert s (insert r (insert q (insert p (C)))), t ≤ a) ∧
      (∀ a ∈ P \ insert t (insert s (insert r (insert q (insert p (C))))), u ≤ a) ∧
      (∀ a ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p (C)))))), v ≤ a) ∧
      (∀ a ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p (C))))))), w ≤ a) ∧
      (∀ a ∈ P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C)))))))), y ≤ a) ∧
      (w ∈ seventhCoreCandidates b ∨ ∃ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), (d, w) ∈ eighthSourcePairs b) ∧
      (∀ d ∈ ({p, q, r, s, t, u, v, w} : Finset ℕ), d ∣ y + 1 →
        ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 27 ∧ j ≤ 7 ∧ y + 1 = 2 ^ a * 11 ^ j * d) ∧
      (∀ d ∈ ({p, q, r, s, t, u, v, w} : Finset ℕ), ∀ e ∈ ({p, q, r, s, t, u, v, w} : Finset ℕ), d ∣ y + 1 → e ∣ y + 1 → d = e) ∧
      ((∀ d ∈ ({p, q, r, s, t, u, v, w} : Finset ℕ), ¬ d ∣ y + 1) →
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ y + 1 → d ∈ C) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  change (∀ (D : Finset ℕ) (j L : ℕ), j ≤ 9 → D ⊆ P → D.card = C.card + j →
    (∀ p ∈ D \ C, p < 10 ^ 39) → 0 < L → L ≤ 10 ^ 30 →
    (∀ p ∈ P \ D, L ≤ p) → (∏ p ∈ P \ D, W p) ≤ W L ^ (12 - j)) → _
  intro hTail
  apply refined_far_nine_of_short_tail_cap_with_correction h hS hm4 he4 hb hCore hAbsent
  intro D j L hj hDP hCard hSmall hL hLHi hFloor
  calc
    (∏ p ∈ P \ D, W p) ≤ W L ^ (12 - j) :=
      hTail D j L hj hDP hCard hSmall hL hLHi hFloor
    _ = W L ^ (12 - j) * 1 := (mul_one _).symm
    _ ≤ W L ^ (12 - j) * ((1 : ℚ) + 1 / 10 ^ 38) :=
      mul_le_mul_of_nonneg_left (by decide +kernel)
        (pow_nonneg (zero_le_one.trans (weight_one L)) _)

/-- A corrected bound on the remaining prime weights sharpens the fifth through ninth
exterior minima. -/
theorem refined_far_nine_of_tail_cap_with_correction {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    (∀ (D : Finset ℕ) (j L : ℕ), D ⊆ P → D.card = C.card + j →
      (∀ p ∈ D \ C, p < 10 ^ 39) → 0 < L → L ≤ 10 ^ 30 →
      (∀ p ∈ P \ D, L ≤ p) → (∏ p ∈ P \ D, W p) ≤ W L ^ (12 - j) * ((1 : ℚ) + 1 / 10 ^ 38)) →
    ∃ p ∈ P \ C,
      ∃ q ∈ P \ insert p (C),
      ∃ r ∈ P \ insert q (insert p (C)),
      ∃ s ∈ P \ insert r (insert q (insert p (C))),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p (C)))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p (C))))),
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p (C)))))),
      ∃ w ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p (C))))))),
      ∃ y ∈ P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C)))))))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ v ∈ seventhCandidates b ∧ w ∈ twelveEighthCandidates b ∧
      fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧ seventhCoreFloor b ≤ u ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < y ∧
      t < 134000000000000000000000 ∧ u < 2340000000000000000000000 ∧
      v < 134000000000000000000000000 ∧ w < 1000000000000000000000000000 ∧ y < 13400000000000000000000000000 ∧
      (∀ a ∈ P \ C, p ≤ a) ∧
      (∀ a ∈ P \ insert p (C), q ≤ a) ∧
      (∀ a ∈ P \ insert q (insert p (C)), r ≤ a) ∧
      (∀ a ∈ P \ insert r (insert q (insert p (C))), s ≤ a) ∧
      (∀ a ∈ P \ insert s (insert r (insert q (insert p (C)))), t ≤ a) ∧
      (∀ a ∈ P \ insert t (insert s (insert r (insert q (insert p (C))))), u ≤ a) ∧
      (∀ a ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p (C)))))), v ≤ a) ∧
      (∀ a ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p (C))))))), w ≤ a) ∧
      (∀ a ∈ P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C)))))))), y ≤ a) ∧
      (w ∈ seventhCoreCandidates b ∨ ∃ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), (d, w) ∈ eighthSourcePairs b) ∧
      (∀ d ∈ ({p, q, r, s, t, u, v, w} : Finset ℕ), d ∣ y + 1 →
        ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 27 ∧ j ≤ 7 ∧ y + 1 = 2 ^ a * 11 ^ j * d) ∧
      (∀ d ∈ ({p, q, r, s, t, u, v, w} : Finset ℕ), ∀ e ∈ ({p, q, r, s, t, u, v, w} : Finset ℕ), d ∣ y + 1 → e ∣ y + 1 → d = e) ∧
      ((∀ d ∈ ({p, q, r, s, t, u, v, w} : Finset ℕ), ¬ d ∣ y + 1) →
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ y + 1 → d ∈ C) := by
  dsimp only
  intro hTail
  exact refined_far_nine_of_short_tail_cap_with_correction h hS hm4 he4 hb hCore hAbsent
    (fun D j L _ => hTail D j L)

/-- An uncorrected tail cap implies the same exterior bounds. -/
theorem refined_far_nine_of_tail_cap {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    (∀ (D : Finset ℕ) (j L : ℕ), D ⊆ P → D.card = C.card + j →
      (∀ p ∈ D \ C, p < 10 ^ 39) → 0 < L → L ≤ 10 ^ 30 →
      (∀ p ∈ P \ D, L ≤ p) → (∏ p ∈ P \ D, W p) ≤ W L ^ (12 - j)) →
    ∃ p ∈ P \ C,
      ∃ q ∈ P \ insert p (C),
      ∃ r ∈ P \ insert q (insert p (C)),
      ∃ s ∈ P \ insert r (insert q (insert p (C))),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p (C)))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p (C))))),
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p (C)))))),
      ∃ w ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p (C))))))),
      ∃ y ∈ P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C)))))))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ v ∈ seventhCandidates b ∧ w ∈ twelveEighthCandidates b ∧
      fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧ seventhCoreFloor b ≤ u ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < y ∧
      t < 134000000000000000000000 ∧ u < 2340000000000000000000000 ∧
      v < 134000000000000000000000000 ∧ w < 1000000000000000000000000000 ∧ y < 13400000000000000000000000000 ∧
      (∀ a ∈ P \ C, p ≤ a) ∧
      (∀ a ∈ P \ insert p (C), q ≤ a) ∧
      (∀ a ∈ P \ insert q (insert p (C)), r ≤ a) ∧
      (∀ a ∈ P \ insert r (insert q (insert p (C))), s ≤ a) ∧
      (∀ a ∈ P \ insert s (insert r (insert q (insert p (C)))), t ≤ a) ∧
      (∀ a ∈ P \ insert t (insert s (insert r (insert q (insert p (C))))), u ≤ a) ∧
      (∀ a ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p (C)))))), v ≤ a) ∧
      (∀ a ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p (C))))))), w ≤ a) ∧
      (∀ a ∈ P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C)))))))), y ≤ a) ∧
      (w ∈ seventhCoreCandidates b ∨ ∃ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), (d, w) ∈ eighthSourcePairs b) ∧
      (∀ d ∈ ({p, q, r, s, t, u, v, w} : Finset ℕ), d ∣ y + 1 →
        ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 27 ∧ j ≤ 7 ∧ y + 1 = 2 ^ a * 11 ^ j * d) ∧
      (∀ d ∈ ({p, q, r, s, t, u, v, w} : Finset ℕ), ∀ e ∈ ({p, q, r, s, t, u, v, w} : Finset ℕ), d ∣ y + 1 → e ∣ y + 1 → d = e) ∧
      ((∀ d ∈ ({p, q, r, s, t, u, v, w} : Finset ℕ), ¬ d ∣ y + 1) →
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ y + 1 → d ∈ C) := by
  dsimp only
  intro hTail
  exact refined_far_nine_of_short_tail_cap h hS hm4 he4 hb hCore hAbsent
    (fun D j L _ => hTail D j L)

#print axioms refined_far_nine_of_tail_cap_with_correction
#print axioms refined_far_nine_of_tail_cap

end OMA.Erdos1052Z11RefinedFarNineWithTailCap
