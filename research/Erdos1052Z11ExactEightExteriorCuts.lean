import Erdos1052Z11EightExteriorBinaryData
import Erdos1052Z11SixthExteriorAfterCore45
import Erdos1052Z11SixExteriorBinaryData
import Erdos1052Z11LargestSimplePrime
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExactEightExteriorCuts

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthSourceSieve (earlierCandidates fifthSourcePairs)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11SixthCoreSieve (sixthCoreFloor sixthCoreCandidates)
open OMA.Erdos1052Z11SixthSourceSieve (sixthSourcePairs)
open OMA.Erdos1052Z11FifthExteriorAfterCore45 (four_prefix_weighted_gap)
open OMA.Erdos1052Z11SixthExteriorAfterCore45 (five_prefix_weighted_gap)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (far_sixth_candidate_cases)
open OMA.Erdos1052Z11EightExteriorBinaryData (eightFifthCandidates eightSixthCandidates first_six_binary_cap)
open OMA.Erdos1052Z11SixExteriorBinaryData (core_binary_sum)
open OMA.Erdos1052Z11LargestSimplePrime (largest_simple_prime_of_balance)
open OMA.Erdos1052Z11ExactBalanceValuations (exact_of_balance)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_le abundance_eq_of_balance)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

private theorem finite_tail_min_lt {m e k L x : ℕ} {P D : Finset ℕ} {G : ℚ}
    (hm : 382 ≤ m) (he : 78 ≤ e) (hD : D ⊆ P) (hCard : (P \ D).card = k)
    (hMin : ∀ y ∈ P \ D, x ≤ y) (hGap : seedRatio 382 78 * (∏ p ∈ D, W p) ≤ G)
    (hAbundance : seedRatio m e * (∏ p ∈ P, W p) = 2)
    (hL : 0 < L) (hG : 0 ≤ G) (hNumeric : G * W L ^ k < 2) : x < L := by
  by_contra hNot
  have hFloor := Nat.le_of_not_gt hNot
  have hW (y : ℕ) : 0 ≤ W y := zero_le_one.trans (weight_one y)
  have hBase := (mul_le_mul_of_nonneg_right (seedRatio_le hm he)
    (Finset.prod_nonneg (fun y _ => hW y))).trans hGap
  have hTail : (∏ y ∈ P \ D, W y) ≤ W L ^ k := by
    rw [← hCard, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun y _ => hW y)
      (fun y hy => weight_antitone_of_pos hL (hFloor.trans (hMin y hy)))
  have hSplit : seedRatio m e * (∏ p ∈ D, W p) * (∏ p ∈ P \ D, W p) = 2 := by
    rw [mul_assoc, mul_comm (∏ p ∈ D, W p), Finset.prod_sdiff hD, hAbundance]
  have hLess := (mul_le_mul hBase hTail (Finset.prod_nonneg (fun y _ => hW y)) hG).trans_lt hNumeric
  exact hLess.ne hSplit

/-- With exactly eight exterior primes, the fifth and sixth lie in shorter
lists and the largest contributes one to the binary valuation. -/
theorem exact_eight_exterior_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    (P \ C).card = 8 →
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)), ∃ t ∈ P \ insert s (insert r (insert q (insert p C))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p C)))), ∃ v w : ℕ,
      P \ insert u (insert t (insert s (insert r (insert q (insert p C))))) = {v, w} ∧
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ eightFifthCandidates b ∧ u ∈ eightSixthCandidates b ∧ fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w % 4 = 1 ∧
      (∀ x ∈ ({p, q, r, s} : Finset ℕ),
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ x + 1 → d ∈ C) ∧
      (∀ d ∈ ({p, q, r, s} : Finset ℕ), d ∣ t + 1 → (d, t) ∈ fifthSourcePairs b) ∧
      (∀ d ∈ ({p, q, r, s, t} : Finset ℕ), d ∣ u + 1 → (d, u) ∈ sixthSourcePairs b) ∧
      ((∀ d ∈ ({p, q, r, s, t} : Finset ℕ), ¬ d ∣ u + 1) → u ∈ sixthCoreCandidates b) ∧
      padicValNat 2 n ≤ 631 + padicValNat 2 (v + 1) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  change (P \ C).card = 8 → _
  intro hEight
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hPair, hrList, hsList, htList, huList,
    hsFloor, htFloor, hpq, hqr, hrs, hst, htu, _, _, _, _, _, hFifth, hSixth, hSupport, htSource, _,
    huSource, _, _, huCore⟩ := far_sixth_candidate_cases h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨htP, htOut⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨huP, huOut⟩ := Finset.mem_sdiff.mp hu
  let D4 := insert s (insert r (insert q (insert p C)))
  let D5 := insert t D4
  let D6 := insert u D5
  have hD4P : D4 ⊆ P :=
    Finset.insert_subset hsP (Finset.insert_subset hrP (Finset.insert_subset hqP (Finset.insert_subset hpP hCoreP)))
  have hD5P : D5 ⊆ P := Finset.insert_subset htP hD4P
  have hD6P : D6 ⊆ P := Finset.insert_subset huP hD5P
  have hD4card : D4.card = C.card + 4 := by
    dsimp only [D4]
    rw [Finset.card_insert_of_notMem hsOut, Finset.card_insert_of_notMem hrOut,
      Finset.card_insert_of_notMem hqOut, Finset.card_insert_of_notMem hpOut]
  have hD5card : D5.card = C.card + 5 := by
    change (insert t D4).card = _
    rw [Finset.card_insert_of_notMem (show t ∉ D4 from htOut), hD4card]
  have hD6card : D6.card = C.card + 6 := by
    change (insert u D5).card = _
    rw [Finset.card_insert_of_notMem (show u ∉ D5 from huOut), hD5card]
  have hPcard : C.card + 8 = P.card := by
    have hSplit := Finset.card_sdiff_add_card_eq_card hCoreP
    change (P \ C).card + C.card = P.card at hSplit
    omega
  have hTail4 : (P \ D4).card = 4 := by
    have hSplit := Finset.card_sdiff_add_card_eq_card hD4P
    omega
  have hTail5 : (P \ D5).card = 3 := by
    have hSplit := Finset.card_sdiff_add_card_eq_card hD5P
    omega
  have hTail6 : (P \ D6).card = 2 := by
    have hSplit := Finset.card_sdiff_add_card_eq_card hD6P
    omega
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCoreP
  have hAbundance := abundance_eq_of_balance hP E
  have hGap4 : seedRatio 382 78 * (∏ x ∈ D4, W x) ≤ 2 - 12 / (10 : ℚ) ^ 23 :=
    four_prefix_weighted_gap hP E hb hCoreP hp hq hr hs hPair hrList hsList hpq hqr hrs
  have hGap5 : seedRatio 382 78 * (∏ x ∈ D5, W x) ≤ 2 - 6 / (10 : ℚ) ^ 24 :=
    five_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hPair hrList hsList htList hsFloor hpq hqr hrs hst
  have htHi : t < 67000000000000000000000 :=
    finite_tail_min_lt hm he hD4P hTail4 hFifth hGap4 hAbundance
      (by decide) (by decide +kernel) (by decide +kernel)
  have huHi : u < 1100000000000000000000000 :=
    finite_tail_min_lt hm he hD5P hTail5 hSixth hGap5 hAbundance
      (by decide) (by decide +kernel) (by decide +kernel)
  have htShort : t ∈ eightFifthCandidates b := Finset.mem_filter.mpr ⟨htList, htHi⟩
  have huShort : u ∈ eightSixthCandidates b := Finset.mem_filter.mpr ⟨huList, huHi⟩
  have hOrderedTail : ∃ v w : ℕ, v < w ∧ P \ D6 = {v, w} := by
    obtain ⟨v, w, hNe, hTail⟩ := Finset.card_eq_two.mp hTail6
    rcases lt_or_gt_of_ne hNe with hLT | hGT
    · exact ⟨v, w, hLT, hTail⟩
    · exact ⟨w, v, hGT, hTail.trans (Finset.pair_comm v w)⟩
  obtain ⟨v, w, hvw, hTail⟩ := hOrderedTail
  have hv : v ∈ P \ D6 := hTail ▸ Finset.mem_insert_self v {w}
  have hw : w ∈ P \ D6 := hTail ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
  have huv : u < v := by
    obtain ⟨hvP, hvOut⟩ := Finset.mem_sdiff.mp hv
    refine lt_of_le_of_ne (hSixth v (Finset.mem_sdiff.mpr ⟨hvP, ?_⟩)) ?_
    · intro hMem
      exact hvOut (Finset.mem_insert_of_mem hMem)
    · intro hEq
      exact hvOut (Finset.mem_insert.mpr (Or.inl hEq.symm))
  have hCoreLt : ∀ b ∈ partners, ∀ x ∈ coreWith2179742219647188991 b, x < fifthCoreFloor b := by
    decide +kernel
  have hWMax (x : ℕ) (hx : x ∈ P) : x ≤ w := by
    by_cases hxD : x ∈ D6
    · simp only [D6, D5, D4, Finset.mem_insert] at hxD
      have huw := huv.trans hvw
      rcases hxD with rfl | rfl | rfl | rfl | rfl | rfl | hC
      · exact huw.le
      · exact (htu.trans huw).le
      · exact (hst.trans (htu.trans huw)).le
      · exact (hrs.trans (hst.trans (htu.trans huw))).le
      · exact (hqr.trans (hrs.trans (hst.trans (htu.trans huw)))).le
      · exact (hpq.trans (hqr.trans (hrs.trans (hst.trans (htu.trans huw))))).le
      · exact (((hCoreLt b hb x hC).trans_le hsFloor).trans (hst.trans (htu.trans huw))).le
    · have hxTail := Finset.mem_sdiff.mpr ⟨hx, hxD⟩
      rw [hTail] at hxTail
      rcases Finset.mem_insert.mp hxTail with hV | hW
      · exact hV ▸ hvw.le
      · exact (Finset.mem_singleton.mp hW) ▸ le_rfl
  obtain ⟨hw4, hwVal⟩ := largest_simple_prime_of_balance hP E hm4 he4 (Finset.mem_sdiff.mp hw).1 hWMax
  let F := ({p, q, r, s} : Finset ℕ)
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  obtain ⟨_, hqFar⟩ := second_data hb hqList hqHi
  obtain ⟨hsSecond, _, hsHi⟩ := Finset.mem_filter.mp hsList
  have hFsub : F ⊆ (earlierCandidates b).filter (· < t) := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hpFar, hpq.trans (hqr.trans (hrs.trans hst))⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hqFar, hqr.trans (hrs.trans hst)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrList, hrs.trans hsHi⟩), hrs.trans hst⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsSecond, hsHi⟩), hst⟩
  have hpNo : p ∉ ({q, r, s} : Finset ℕ) := by
    simp [hpq.ne, (hpq.trans hqr).ne, (hpq.trans (hqr.trans hrs)).ne]
  have hqNo : q ∉ ({r, s} : Finset ℕ) := by simp [hqr.ne, (hqr.trans hrs).ne]
  have hrNo : r ∉ ({s} : Finset ℕ) := by simp [hrs.ne]
  have hFcard : F.card = 4 := by
    dsimp only [F]
    rw [Finset.card_insert_of_notMem hpNo, Finset.card_insert_of_notMem hqNo,
      Finset.card_insert_of_notMem hrNo, Finset.card_singleton]
  have hFirstSix := first_six_binary_cap hb htShort huShort htu hFsub hFcard
  let val (x : ℕ) := padicValNat 2 (x + 1)
  have hValProd : (∏ x ∈ P, (x + 1)).factorization 2 = ∑ x ∈ P, val x := by
    simpa only [val, Nat.factorization_def _ Nat.prime_two] using
      (show (∏ x ∈ P, (x + 1)).factorization 2 = ∑ x ∈ P, (x + 1).factorization 2 from
        Nat.factorization_prod_apply (fun x _ => Nat.succ_ne_zero x))
  have hValSplit : (∑ x ∈ P, val x) =
      (∑ x ∈ C, val x) + ((∑ x ∈ F, val x) + val t + val u) + val v + val w := by
    rw [← Finset.sum_sdiff hD6P, hTail, Finset.sum_insert (show v ∉ ({w} : Finset ℕ) by simpa using hvw.ne),
      Finset.sum_singleton]
    dsimp only [D6, D5, D4, F]
    rw [Finset.sum_insert huOut, Finset.sum_insert htOut, Finset.sum_insert hsOut, Finset.sum_insert hrOut,
      Finset.sum_insert hqOut, Finset.sum_insert hpOut, Finset.sum_insert hpNo, Finset.sum_insert hqNo,
      Finset.sum_insert hrNo, Finset.sum_singleton]
    ac_rfl
  have hValEq := (exact_of_balance hP E hm4 he4).1
  change (∏ x ∈ P, (x + 1)).factorization 2 = padicValNat 2 n at hValEq
  rw [hValProd, hValSplit] at hValEq
  change (∑ x ∈ F, val x) + val t + val u ≤ 251 at hFirstSix
  have hCVal : (∑ x ∈ C, val x) = 379 := core_binary_sum hb
  change val w = 1 at hwVal
  have hmBound : padicValNat 2 n ≤ 631 + val v := by omega
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, w, hTail, hPair, hrList, hsList, htShort,
    huShort, hsFloor, htFloor, hpq, hqr, hrs, hst, htu, huv, hvw, hw4, hSupport, htSource,
    fun d hd hDiv => (huSource d hd hDiv).1, huCore, hmBound⟩

end OMA.Erdos1052Z11ExactEightExteriorCuts
