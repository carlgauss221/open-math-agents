import Erdos1052Z11ShortNinthExterior
import Erdos1052Z11TwelveEighthCandidates
import Erdos1052Z11NinthSourceShapeOnTwelve
import Erdos1052Z11ExactTwelveTail
import Erdos1052Z11ExactEightExteriorCuts
import Erdos1052Z11ExcludeExactTenExterior
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExactTwelveExteriorCuts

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
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreFloor seventhCoreCandidates)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11EighthSourceSieve (eighthSourcePairs)
open OMA.Erdos1052Z11ShortNinthExterior (far_ninth_short_minimum)
open OMA.Erdos1052Z11TenEighthCandidates (tenEighthCandidates ten_eighth_candidates_of_support)
open OMA.Erdos1052Z11TwelveEighthCandidates (twelveEighthCandidates twelve_eighth_candidates_of_support)
open OMA.Erdos1052Z11NinthSourceShapeOnTwelve (ninth_source_shape_on_twelve)
open OMA.Erdos1052Z11ExactTwelveTail (ordered_triple_of_card_three binary_valuation_of_three_tail)
open OMA.Erdos1052Z11FifthExteriorAfterCore45 (four_prefix_weighted_gap)
open OMA.Erdos1052Z11SixthExteriorAfterCore45 (five_prefix_weighted_gap)
open OMA.Erdos1052Z11SeventhExteriorAfterCore45 (six_prefix_weighted_gap)
open OMA.Erdos1052Z11EighthExteriorAfterCore45 (seven_prefix_weighted_gap)
open OMA.Erdos1052Z11NinthExteriorAfterCore45 (eight_prefix_weighted_gap)
open OMA.Erdos1052Z11SixExteriorBinaryData (core_binary_sum)
open OMA.Erdos1052Z11LargestSimplePrime (largest_simple_prime_of_balance)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExcludeExactTenExterior (twelve_exterior_primes)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private finite_tail_min_lt from Erdos1052Z11ExactEightExteriorCuts
open private far_floor from Erdos1052Z11SuppliesFirstShape

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

/-- Exactly twelve exterior primes give shorter windows for ranks five through nine and three ordered remaining primes. -/
theorem exact_twelve_exterior_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    (P \ C).card = 12 →
    ∃ p ∈ P \ C,
      ∃ q ∈ P \ insert p (C),
      ∃ r ∈ P \ insert q (insert p (C)),
      ∃ s ∈ P \ insert r (insert q (insert p (C))),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p (C)))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p (C))))),
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p (C)))))),
      ∃ w ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p (C))))))),
      ∃ y ∈ P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C)))))))),
      ∃ x z Z : ℕ,
      P \ insert y (insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C))))))))) = {x,z,Z} ∧
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ v ∈ seventhCandidates b ∧ w ∈ twelveEighthCandidates b ∧
      fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧ seventhCoreFloor b ≤ u ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < y ∧ y < x ∧ x < z ∧ z < Z ∧ Z % 4 = 1 ∧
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
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ y + 1 → d ∈ C) ∧
      394 ≤ padicValNat 2 n ∧
      padicValNat 2 n = 380 + padicValNat 2 (p + 1) + padicValNat 2 (q + 1) + padicValNat 2 (r + 1) +
        padicValNat 2 (s + 1) + padicValNat 2 (t + 1) + padicValNat 2 (u + 1) + padicValNat 2 (v + 1) +
        padicValNat 2 (w + 1) + padicValNat 2 (y + 1) + padicValNat 2 (x + 1) + padicValNat 2 (z + 1) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  change (P \ C).card = 12 → _
  intro hTwelve
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy, hPair, hrList, hsList, htList,
    huList, hvList, hsFloor, htFloor, huFloor, hpq, hqr, hrs, hst, htu, huv, hvw, hwy, _, _, _, _,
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
  obtain ⟨hyP, hyOut⟩ := Finset.mem_sdiff.mp hy
  let D4 := insert s (insert r (insert q (insert p (C))))
  let D5 := insert t D4
  let D6 := insert u D5
  let D7 := insert v D6
  let D8 := insert w D7
  let D9 := insert y D8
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
  have hD9P : D9 ⊆ P := Finset.insert_subset hyP hD8P
  have hD9card : D9.card = C.card + 9 := by
    change (insert y D8).card = _
    rw [Finset.card_insert_of_notMem (show y ∉ D8 from hyOut), hD8card]
  have hPcard : C.card + 12 = P.card := by
    have hSplit := Finset.card_sdiff_add_card_eq_card hCoreP
    change (P \ C).card + C.card = P.card at hSplit
    omega
  have hTailCard {D : Finset ℕ} {k : ℕ} (hDP : D ⊆ P) (hDcard : D.card = C.card + k) :
      (P \ D).card + k = 12 := by
    have hSplit := Finset.card_sdiff_add_card_eq_card hDP
    omega
  have hTail4 : (P \ D4).card = 8 := by have := hTailCard hD4P hD4card; omega
  have hTail5 : (P \ D5).card = 7 := by have := hTailCard hD5P hD5card; omega
  have hTail6 : (P \ D6).card = 6 := by have := hTailCard hD6P hD6card; omega
  have hTail7 : (P \ D7).card = 5 := by have := hTailCard hD7P hD7card; omega
  have hTail8 : (P \ D8).card = 4 := by have := hTailCard hD8P hD8card; omega
  have hTail9 : (P \ D9).card = 3 := by have := hTailCard hD9P hD9card; omega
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
    finite_tail_min_lt hm he hD4P hTail4 hFifth hGap4 hAbundance (by decide) (by decide +kernel) (by decide +kernel)
  have huHi : u < 2340000000000000000000000 :=
    finite_tail_min_lt hm he hD5P hTail5 hSixth hGap5 hAbundance (by decide) (by decide +kernel) (by decide +kernel)
  have hvHi : v < 134000000000000000000000000 :=
    finite_tail_min_lt hm he hD6P hTail6 hSeventh hGap6 hAbundance (by decide) (by decide +kernel) (by decide +kernel)
  have hwHi : w < 1000000000000000000000000000 :=
    finite_tail_min_lt hm he hD7P hTail7 hEighth hGap7 hAbundance (by decide) (by decide +kernel) (by decide +kernel)
  have hyHi : y < 13400000000000000000000000000 :=
    finite_tail_min_lt hm he hD8P hTail8 hNinth hGap8 hAbundance (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨hwList, hwEligible⟩ := twelve_eighth_candidates_of_support hP E hm4 he4 hb hCoreP hwP hwOut hvList
    huFloor huv hvw hwHi hwCore (fun d hd hDiv => (hwSource d hd hDiv).1)
  obtain ⟨x, z, Z, hxz, hzZ, hTail⟩ := ordered_triple_of_card_three hTail9
  have hx : x ∈ P \ D9 := hTail ▸ Finset.mem_insert_self x {z,Z}
  have hZ : Z ∈ P \ D9 := hTail ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self Z))
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  have hyx : y < x := by
    refine lt_of_le_of_ne (hNinth x (Finset.mem_sdiff.mpr ⟨hxP, ?_⟩)) ?_
    · intro hMem
      exact hxOut (Finset.mem_insert_of_mem hMem)
    · intro hEq
      exact hxOut (Finset.mem_insert.mpr (Or.inl hEq.symm))
  have hCoreLt : ∀ b ∈ partners, ∀ a ∈ coreWith2179742219647188991 b, a < fifthCoreFloor b := by
    decide +kernel
  have hxZ := hxz.trans hzZ
  have hyZ := hyx.trans hxZ
  have hwZ := hwy.trans hyZ
  have hvZ := hvw.trans hwZ
  have huZ := huv.trans hvZ
  have htZ := htu.trans huZ
  have hsZ := hst.trans htZ
  have hrZ := hrs.trans hsZ
  have hqZ := hqr.trans hrZ
  have hpZ := hpq.trans hqZ
  have hZMax (a : ℕ) (ha : a ∈ P) : a ≤ Z := by
    by_cases haD : a ∈ D9
    · simp only [D9, D8, D7, D6, D5, D4, Finset.mem_insert] at haD
      rcases haD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hC
      · exact hyZ.le
      · exact hwZ.le
      · exact hvZ.le
      · exact huZ.le
      · exact htZ.le
      · exact hsZ.le
      · exact hrZ.le
      · exact hqZ.le
      · exact hpZ.le
      · exact ((hCoreLt b hb a hC).trans_le hsFloor).le.trans hsZ.le
    · have haT := Finset.mem_sdiff.mpr ⟨ha,haD⟩
      rw [hTail] at haT
      simp only [Finset.mem_insert, Finset.mem_singleton] at haT
      rcases haT with rfl | rfl | rfl
      · exact hxZ.le
      · exact hzZ.le
      · exact le_rfl
  obtain ⟨hZ4, hZVal⟩ := largest_simple_prime_of_balance hP E hm4 he4 (Finset.mem_sdiff.mp hZ).1 hZMax
  let val (a : ℕ) := padicValNat 2 (a + 1)
  have hVal := binary_valuation_of_three_tail hP E hm4 he4 hD9P hTail hxz hzZ hZVal
  change padicValNat 2 n = (∑ a ∈ D9, val a) + val x + val z + 1 at hVal
  dsimp only [D9, D8, D7, D6, D5, D4] at hVal
  rw [Finset.sum_insert hyOut, Finset.sum_insert hwOut, Finset.sum_insert hvOut, Finset.sum_insert huOut,
    Finset.sum_insert htOut, Finset.sum_insert hsOut, Finset.sum_insert hrOut, Finset.sum_insert hqOut,
    Finset.sum_insert hpOut, (show (∑ a ∈ C, val a) = 379 from core_binary_sum hb)] at hVal
  have hmEq : padicValNat 2 n = 380 + val p + val q + val r + val s + val t + val u + val v +
      val w + val y + val x + val z := by
    rw [hVal]
    ring
  have hmLo := (twelve_exterior_primes h hS hm4 he4 hb hCore hAbsent).2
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
  have hyOut' : y ∉ C ∪ U := by rwa [hUnion]
  have hySupport' (d : ℕ) (hdPr : d.Prime) (hd2 : d ≠ 2) (hd11 : d ≠ 11) (hdD : d ∣ y + 1) : d ∈ C ∪ U := by
    rw [hUnion]
    exact hySupport d hdPr hd2 hd11 hdD
  obtain ⟨hySource, hyUnique, hyCore⟩ := ninth_source_shape_on_twelve hP E hm4 he4 hb hCoreP hUP hUFloors
    hyP hyOut' hySupport' hyHi
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy, x, z, Z, hTail, hPair, hrList,
    hsList, htList, huList, hvList, hwList, hsFloor, htFloor, huFloor, hpq, hqr, hrs, hst, htu, huv,
    hvw, hwy, hyx, hxz, hzZ, hZ4, htHi, huHi, hvHi, hwHi, hyHi, hFirst, hSecond, hThird, hFourth,
    hFifth, hSixth, hSeventh, hEighth, hNinth, hwEligible, hySource, hyUnique, hyCore, hmLo, hmEq⟩

end OMA.Erdos1052Z11ExactTwelveExteriorCuts
