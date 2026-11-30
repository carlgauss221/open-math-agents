import Erdos1052Z11TwelvePrefixSieve
import Erdos1052Z11TwelveNinthCandidateCases
import Erdos1052Z11SeventhEligibilityFromMinimum
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelveExteriorTailBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11SixthCoreSieve (sixthCoreFloor)
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreFloor)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11TwelveEighthCandidates (twelveEighthCandidates)
open OMA.Erdos1052Z11TwelveNinthCandidateCases (twelveNinthCandidates twelve_ninth_candidate_of_support)
open OMA.Erdos1052Z11ExactTwelveExteriorCuts (exact_twelve_exterior_cases)
open OMA.Erdos1052Z11TwelveNinthSupplyingCases (ninth_earlier_of_prefix)
open OMA.Erdos1052Z11SeventhEligibilityFromMinimum (seventh_earlier_subset seventh_eligibility_from_minimum)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance seedRatio seedRatio_le)
open OMA.Erdos1052Z11FiniteTailWeightBounds (seeded_prefix_tail_ge_two)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts prefixProducts tenPrefixFeasible)
open OMA.Erdos1052Z11TenPrefixArithmetic (ten_prefix_feasible_of_ratios)
open OMA.Erdos1052Z11TwelvePrefixArithmetic (tail_lt_of_twelve_prefix_checks)
open OMA.Erdos1052Z11TwelvePrefixSieve (twelve_prefix_checks)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private W weight_one from Erdos1052Z11Without240283
open private coreWeight core_weight_eq from Erdos1052Z11FourthPrefixGapSieve
open private ratio_weight from Erdos1052Z11EightExteriorSixGapSieve
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private core_prod_lt_two from Erdos1052Z11FifthExteriorAfterCore45
open private free free_data from Erdos1052Z11Core45FarSieveData
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source

set_option maxRecDepth 26000
set_option maxHeartbeats 12000000

/-- The abundance constraints bound the tenth and eleventh ordered exterior primes. -/
theorem exact_twelve_tail_bounds {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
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
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ v ∈ seventhCandidates b ∧ w ∈ twelveEighthCandidates b ∧ y ∈ twelveNinthCandidates b ∧
      fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧ seventhCoreFloor b ≤ u ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < y ∧ y < x ∧ x < z ∧ z < Z ∧ Z % 4 = 1 ∧
      t < 134000000000000000000000 ∧ u < 2340000000000000000000000 ∧
      v < 134000000000000000000000000 ∧ w < 1000000000000000000000000000 ∧ y < 13400000000000000000000000000 ∧
      x < (52 : ℕ) * 10 ^ 28 ∧ z < (5 : ℕ) * 10 ^ 59 ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ x + 1 →
        d ∈ insert y (insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))))) ∧
      394 ≤ padicValNat 2 n ∧ 78 ≤ n.factorization 11 ∧
      padicValNat 2 n = 380 + padicValNat 2 (p + 1) + padicValNat 2 (q + 1) + padicValNat 2 (r + 1) +
        padicValNat 2 (s + 1) + padicValNat 2 (t + 1) + padicValNat 2 (u + 1) + padicValNat 2 (v + 1) +
        padicValNat 2 (w + 1) + padicValNat 2 (y + 1) + padicValNat 2 (x + 1) + padicValNat 2 (z + 1) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  change (P \ C).card = 12 → _
  intro hTwelve
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy, x, z, Z, hTail,
    hPair, hrList, hsList, htList, huList, hvList, hwList, hsFloor, htFloor, huFloor,
    hpq, hqr, hrs, hst, htu, huv, hvw, hwy, hyx, hxz, hzZ, hZ4, htHi, huHi, hvHi, hwHi, hyHi,
    hFirst, hSecond, hThird, hFourth, hFifth, hSixth, hSeventh, hEighth, hNinth,
    hwEligible, hyShape, _, hyCoreSupport, hm394, hmVal⟩ := exact_twelve_exterior_cases h hS hm4 he4 hb hCore hAbsent hTwelve
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCoreP
  have hAbundance := abundance_eq_of_balance hP E
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  have hpPos : 0 < p := (hP p hpP).1.pos
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  have hqPos : 0 < q := (hP q hqP).1.pos
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  have hrPos : 0 < r := (hP r hrP).1.pos
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  have hsPos : 0 < s := (hP s hsP).1.pos
  obtain ⟨htP, htOut⟩ := Finset.mem_sdiff.mp ht
  have htPos : 0 < t := (hP t htP).1.pos
  obtain ⟨huP, huOut⟩ := Finset.mem_sdiff.mp hu
  have huPos : 0 < u := (hP u huP).1.pos
  obtain ⟨hvP, hvOut⟩ := Finset.mem_sdiff.mp hv
  have hvPos : 0 < v := (hP v hvP).1.pos
  obtain ⟨hwP, hwOut⟩ := Finset.mem_sdiff.mp hw
  have hwPos : 0 < w := (hP w hwP).1.pos
  obtain ⟨hyP, hyOut⟩ := Finset.mem_sdiff.mp hy
  have hyPos : 0 < y := (hP y hyP).1.pos
  let D1 := insert p C
  have hD1P : D1 ⊆ P := Finset.insert_subset hpP hCoreP
  have hD1Card : D1.card = C.card + 1 := by
    change (insert p C).card = _
    rw [Finset.card_insert_of_notMem (show p ∉ C from hpOut)]
  let D2 := insert q D1
  have hD2P : D2 ⊆ P := Finset.insert_subset hqP hD1P
  have hD2Card : D2.card = C.card + 2 := by
    change (insert q D1).card = _
    rw [Finset.card_insert_of_notMem (show q ∉ D1 from hqOut), hD1Card]
  let D3 := insert r D2
  have hD3P : D3 ⊆ P := Finset.insert_subset hrP hD2P
  have hD3Card : D3.card = C.card + 3 := by
    change (insert r D2).card = _
    rw [Finset.card_insert_of_notMem (show r ∉ D2 from hrOut), hD2Card]
  let D4 := insert s D3
  have hD4P : D4 ⊆ P := Finset.insert_subset hsP hD3P
  have hD4Card : D4.card = C.card + 4 := by
    change (insert s D3).card = _
    rw [Finset.card_insert_of_notMem (show s ∉ D3 from hsOut), hD3Card]
  let D5 := insert t D4
  have hD5P : D5 ⊆ P := Finset.insert_subset htP hD4P
  have hD5Card : D5.card = C.card + 5 := by
    change (insert t D4).card = _
    rw [Finset.card_insert_of_notMem (show t ∉ D4 from htOut), hD4Card]
  let D6 := insert u D5
  have hD6P : D6 ⊆ P := Finset.insert_subset huP hD5P
  have hD6Card : D6.card = C.card + 6 := by
    change (insert u D5).card = _
    rw [Finset.card_insert_of_notMem (show u ∉ D5 from huOut), hD5Card]
  let D7 := insert v D6
  have hD7P : D7 ⊆ P := Finset.insert_subset hvP hD6P
  have hD7Card : D7.card = C.card + 7 := by
    change (insert v D6).card = _
    rw [Finset.card_insert_of_notMem (show v ∉ D6 from hvOut), hD6Card]
  let D8 := insert w D7
  have hD8P : D8 ⊆ P := Finset.insert_subset hwP hD7P
  have hD8Card : D8.card = C.card + 8 := by
    change (insert w D7).card = _
    rw [Finset.card_insert_of_notMem (show w ∉ D7 from hwOut), hD7Card]
  let D9 := insert y D8
  have hD9P : D9 ⊆ P := Finset.insert_subset hyP hD8P
  have hD9Card : D9.card = C.card + 9 := by
    change (insert y D8).card = _
    rw [Finset.card_insert_of_notMem (show y ∉ D8 from hyOut), hD8Card]
  have hxDiff : x ∈ P \ D9 := hTail ▸ Finset.mem_insert_self x {z, Z}
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hxDiff
  have hxMin : ∀ a ∈ P \ D9, x ≤ a := by
    intro a ha
    rw [hTail] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact le_rfl
    · exact hxz.le
    · exact (hxz.trans hzZ).le
  have hxSupport := factors_in_core_of_lt_twice_floor hP E
    (fun a ha haOut => hxMin a (Finset.mem_sdiff.mpr ⟨ha, haOut⟩)) hxP
    (by simpa only [two_mul] using Nat.add_lt_add_left (hP x hxP).1.one_lt x)
  have hCSub : C ⊆ D8 :=
    (Finset.subset_insert p C).trans ((Finset.subset_insert q D1).trans
      ((Finset.subset_insert r D2).trans ((Finset.subset_insert s D3).trans
        ((Finset.subset_insert t D4).trans ((Finset.subset_insert u D5).trans
          ((Finset.subset_insert v D6).trans (Finset.subset_insert w D7)))))))
  have hyOutC : y ∉ C := fun hyC => hyOut (hCSub hyC)
  have hCatalog := ninth_earlier_of_prefix hb hPair hrList hsList htList huList hvList hwList hrs
  obtain ⟨hyList, hyEligible⟩ := twelve_ninth_candidate_of_support hP E hm4 he4 hb hCoreP hyP hyOutC
    hCatalog hwList hwy hyHi hyShape hyCoreSupport
  let U6 : Finset ℕ := {p, q, r, s, t, u}
  have hD6Union : D6 = C ∪ U6 := by
    ext a
    simp only [D6,D5,D4,D3,D2,D1,U6,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      or_assoc, or_left_comm, or_comm]
  have hU6P : U6 ⊆ P := Finset.Subset.trans (Finset.subset_union_right (s₁ := C)) (hD6Union ▸ hD6P)
  have hvEarlier := seventh_earlier_subset hb hPair hrList hsList htList huList hrs
  have hvEligible := seventh_eligibility_from_minimum hP E hm4 he4 hb hCoreP hU6P hvEarlier hvP
    (hD6Union ▸ hvOut) (hD6Union ▸ hSeventh) (hvHi.trans (by decide)) huFloor huv
  let U := ({p, q, r, s, t, u, v, w, y} : Finset ℕ)
  have hUP : U ⊆ P := by
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpP
    · exact hqP
    · exact hrP
    · exact hsP
    · exact htP
    · exact huP
    · exact hvP
    · exact hwP
    · exact hyP
  obtain ⟨hFreeCore, hFree11, _⟩ := free_data b hb
  have hUnique := (facts hP (supported_eleven (e := n.factorization 11)) E).2.2.1
  have hDisjoint (d : ℕ) (hd : d ∈ free b) :
      ∀ x ∈ U, ∀ y ∈ U, d ∣ x + 1 → d ∣ y + 1 → x = y := by
    obtain ⟨hdPr, hd2⟩ := hP d (hCoreP (hFreeCore hd))
    have hd11 : d ≠ 11 := fun eq => hFree11 (eq ▸ hd)
    intro x hx y hy hxDiv hyDiv
    exact hUnique d hdPr hd2 (by simpa using hd11) x (hUP hx) y (hUP hy) hxDiv hyDiv
  have hInsertRatio {D : Finset ℕ} {R : ℕ × ℕ} {x : ℕ} (hx : 0 < x) (hOut : x ∉ D)
      (hRatio : (∏ r ∈ D, W r) = (R.1 : ℚ) / R.2) :
      (∏ r ∈ insert x D, W r) = ((extendProducts R x).1 : ℚ) / (extendProducts R x).2 := by
    rw [Finset.prod_insert hOut, mul_comm (W x), hRatio]
    exact ratio_weight hx
  let R0 := prefixProducts b []
  have hRatio0 : (∏ x ∈ C, W x) = (R0.1 : ℚ) / R0.2 := (core_weight_eq hb).symm
  let R1 := prefixProducts b [p]
  have hRatio1 : (∏ x ∈ D1, W x) = (R1.1 : ℚ) / R1.2 :=
    hInsertRatio hpPos hpOut hRatio0
  let R2 := prefixProducts b [p, q]
  have hRatio2 : (∏ x ∈ D2, W x) = (R2.1 : ℚ) / R2.2 :=
    hInsertRatio hqPos hqOut hRatio1
  let R3 := prefixProducts b [p, q, r]
  have hRatio3 : (∏ x ∈ D3, W x) = (R3.1 : ℚ) / R3.2 :=
    hInsertRatio hrPos hrOut hRatio2
  let R4 := prefixProducts b [p, q, r, s]
  have hRatio4 : (∏ x ∈ D4, W x) = (R4.1 : ℚ) / R4.2 :=
    hInsertRatio hsPos hsOut hRatio3
  let R5 := prefixProducts b [p, q, r, s, t]
  have hRatio5 : (∏ x ∈ D5, W x) = (R5.1 : ℚ) / R5.2 :=
    hInsertRatio htPos htOut hRatio4
  let R6 := prefixProducts b [p, q, r, s, t, u]
  have hRatio6 : (∏ x ∈ D6, W x) = (R6.1 : ℚ) / R6.2 :=
    hInsertRatio huPos huOut hRatio5
  let R7 := prefixProducts b [p, q, r, s, t, u, v]
  have hRatio7 : (∏ x ∈ D7, W x) = (R7.1 : ℚ) / R7.2 :=
    hInsertRatio hvPos hvOut hRatio6
  let R8 := prefixProducts b [p, q, r, s, t, u, v, w]
  have hRatio8 : (∏ x ∈ D8, W x) = (R8.1 : ℚ) / R8.2 :=
    hInsertRatio hwPos hwOut hRatio7
  let R9 := prefixProducts b [p, q, r, s, t, u, v, w, y]
  have hRatio9 : (∏ x ∈ D9, W x) = (R9.1 : ℚ) / R9.2 :=
    hInsertRatio hyPos hyOut hRatio8
  have hDenPos {D : Finset ℕ} {R : ℕ × ℕ}
      (hRatio : (∏ x ∈ D, W x) = (R.1 : ℚ) / R.2) : 0 < R.2 := by
    by_contra! h
    have hZero : R.2 = 0 := by omega
    have hPos : 0 < ∏ x ∈ D, W x := Finset.prod_pos fun x _ => zero_lt_one.trans_le (weight_one x)
    rw [hRatio, hZero, Nat.cast_zero, div_zero] at hPos
    exact (lt_irrefl _ hPos)
  have hTotalCard := Finset.card_sdiff_add_card_eq_card hCoreP
  change (P \ C).card + C.card = P.card at hTotalCard
  have hFeasible {D : Finset ℕ} {R : ℕ × ℕ} {x j : ℕ} (hDP : D ⊆ P) (hDC : D.card = C.card + j)
      (hFloor : ∀ z ∈ P \ D, x ≤ z) (hx : 0 < x) (hRatio : (∏ z ∈ D, W z) = (R.1 : ℚ) / R.2) :
      tenPrefixFeasible R x (12 - j) := by
    have hTailCard : (P \ D).card = 12 - j := by
      have hCard := Finset.card_sdiff_add_card_eq_card hDP
      omega
    have hRaw := core_prod_lt_two hP E hDP
    have hUpper := seeded_prefix_tail_ge_two hm he hDP hTailCard hFloor hx hAbundance
    rw [hRatio] at hRaw hUpper
    exact ten_prefix_feasible_of_ratios (hDenPos hRatio) hx hRaw hUpper
  have hLater {D : Finset ℕ} {x : ℕ} (hMin : ∀ z ∈ P \ D, x ≤ z) :
      ∀ z ∈ P \ insert x D, x ≤ z := by
    intro z hz
    obtain ⟨hzP, hzOut⟩ := Finset.mem_sdiff.mp hz
    exact hMin z (Finset.mem_sdiff.mpr ⟨hzP, fun hD => hzOut (Finset.mem_insert_of_mem hD)⟩)
  have hF1 : tenPrefixFeasible R1 p 11 :=
    hFeasible hD1P hD1Card (hLater hFirst) hpPos hRatio1
  have hF2 : tenPrefixFeasible R2 q 10 :=
    hFeasible hD2P hD2Card (hLater hSecond) hqPos hRatio2
  have hF3 : tenPrefixFeasible R3 r 9 :=
    hFeasible hD3P hD3Card (hLater hThird) hrPos hRatio3
  have hF4 : tenPrefixFeasible R4 s 8 :=
    hFeasible hD4P hD4Card (hLater hFourth) hsPos hRatio4
  have hF5 : tenPrefixFeasible R5 t 7 :=
    hFeasible hD5P hD5Card (hLater hFifth) htPos hRatio5
  have hF6 : tenPrefixFeasible R6 u 6 :=
    hFeasible hD6P hD6Card (hLater hSixth) huPos hRatio6
  have hF7 : tenPrefixFeasible R7 v 5 :=
    hFeasible hD7P hD7Card (hLater hSeventh) hvPos hRatio7
  have hF8 : tenPrefixFeasible R8 w 4 :=
    hFeasible hD8P hD8Card (hLater hEighth) hwPos hRatio8
  have hF9 : tenPrefixFeasible R9 y 3 :=
    hFeasible hD9P hD9Card (hLater hNinth) hyPos hRatio9
  have hChecks := twelve_prefix_checks hb hPair hrList hsList htList huList hvList hwList hyList hsFloor
    hqr hrs hst htu huv hvw hwy htHi huHi hvHi hyHi hDisjoint hvEligible hwEligible hyEligible
    hF1 hF2 hF3 hF4 hF5 hF6 hF7 hF8 hF9
  have hProd : (∏ a ∈ P, W a) = (∏ a ∈ D9, W a) * W x * W z * W Z := by
    have hxNot : x ∉ ({z, Z} : Finset ℕ) := by simp [hxz.ne, (hxz.trans hzZ).ne]
    have hzNot : z ∉ ({Z} : Finset ℕ) := by simpa using hzZ.ne
    rw [← Finset.prod_sdiff hD9P, hTail, Finset.prod_insert hxNot, Finset.prod_insert hzNot, Finset.prod_singleton]
    ring
  have hW (a : ℕ) : 0 ≤ W a := zero_le_one.trans (weight_one a)
  have hUpper : 2 ≤ seedRatio 382 78 * ((R9.1 : ℚ) / R9.2) * W x * W z * W Z := by
    rw [← hRatio9]
    have hIneq : seedRatio (padicValNat 2 n) (n.factorization 11) *
        (∏ a ∈ D9, W a) * W x * W z * W Z ≤
        seedRatio 382 78 * (∏ a ∈ D9, W a) * W x * W z * W Z :=
      mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (seedRatio_le hm he) (Finset.prod_nonneg fun a _ => hW a)) (hW x)) (hW z)) (hW Z)
    rw [hProd] at hAbundance
    have hEq : seedRatio (padicValNat 2 n) (n.factorization 11) * (∏ a ∈ D9, W a) * W x * W z * W Z = 2 :=
      by simpa only [mul_assoc] using hAbundance
    exact hEq ▸ hIneq
  have hxDP : insert x D9 ⊆ P := Finset.insert_subset hxP hD9P
  have hRaw10 := core_prod_lt_two hP E hxDP
  rw [Finset.prod_insert hxOut, hRatio9, mul_comm (W x)] at hRaw10
  obtain ⟨hxHi, hzHi⟩ := tail_lt_of_twelve_prefix_checks (hDenPos hRatio9) hyx hxz.le hzZ.le hRaw10 hUpper hChecks
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy, x, z, Z, hTail,
    hPair, hrList, hsList, htList, huList, hvList, hwList, hyList, hsFloor, htFloor, huFloor,
    hpq, hqr, hrs, hst, htu, huv, hvw, hwy, hyx, hxz, hzZ, hZ4, htHi, huHi, hvHi, hwHi, hyHi,
    hxHi, hzHi, hxSupport, hm394, he, hmVal⟩

end OMA.Erdos1052Z11TwelveExteriorTailBounds
