import Erdos1052Z11TwelvePrefixSieve
import Erdos1052Z11TwelveNinthCandidateCases
import Erdos1052Z11SeventhEligibilityFromMinimum
import Erdos1052Z11RefinedFarNineWithTailCap
import Erdos1052Z11AbundanceTailWithFourLarge
import Erdos1052Z11FourLargeExteriorsWithCompositeBinaryHalf
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarFourteenCompositeTenthBound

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
open OMA.Erdos1052Z11TwelveNinthSupplyingCases (ninth_earlier_of_prefix)
open OMA.Erdos1052Z11SeventhEligibilityFromMinimum (seventh_earlier_subset seventh_eligibility_from_minimum)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance seedRatio seedRatio_le seedRatio_nonneg)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts prefixProducts tenPrefixFeasible)
open OMA.Erdos1052Z11TenPrefixArithmetic (ten_prefix_feasible_of_ratios)
open OMA.Erdos1052Z11TwelvePrefixArithmetic (tenth_lt_of_twelve_prefix_checks)
open OMA.Erdos1052Z11TwelvePrefixSieve (twelve_prefix_checks)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private W weight_one from Erdos1052Z11Without240283
open private coreWeight core_weight_eq from Erdos1052Z11FourthPrefixGapSieve
open private ratio_weight from Erdos1052Z11EightExteriorSixGapSieve
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private core_prod_lt_two from Erdos1052Z11FifthExteriorAfterCore45
open private free free_data from Erdos1052Z11Core45FarSieveData
open private supported_eleven from Erdos1052Z11UniqueSource862117
open OMA.Erdos1052Z11RefinedFarNineWithTailCap (refined_far_nine_of_tail_cap)
open OMA.Erdos1052Z11AbundanceTailWithFourLarge (abundance_tail_le_pow_of_four_large)
open OMA.Erdos1052Z11FourLargeExteriorsWithCompositeBinaryHalf
  (core45_four_large_exteriors_of_composite_binary_half)

open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

private theorem abundance_upper_of_tail_bound {P D : Finset ℕ} {m e L k : ℕ}
    (hm : 382 ≤ m) (he : 78 ≤ e) (hDP : D ⊆ P)
    (hE : seedRatio m e * (∏ p ∈ P, W p) = 2)
    (hTail : (∏ p ∈ P \ D, W p) ≤ W L ^ k) :
    2 ≤ seedRatio 382 78 * (∏ p ∈ D, W p) * W L ^ k := by
  have hW (p : ℕ) : 0 ≤ W p := zero_le_one.trans (weight_one p)
  have hDNonneg : 0 ≤ ∏ p ∈ D, W p := Finset.prod_nonneg fun p _ => hW p
  have hTailNonneg : 0 ≤ ∏ p ∈ P \ D, W p := Finset.prod_nonneg fun p _ => hW p
  have hBase := mul_le_mul_of_nonneg_right (seedRatio_le hm he) hDNonneg
  have hUpper := mul_le_mul hBase hTail hTailNonneg
    (mul_nonneg (seedRatio_nonneg _ _) hDNonneg)
  have hSplit : seedRatio m e * (∏ p ∈ D, W p) * (∏ p ∈ P \ D, W p) = 2 := by
    rw [mul_assoc, mul_comm (∏ p ∈ D, W p), Finset.prod_sdiff hDP, hE]
  rw [hSplit] at hUpper
  exact hUpper

private theorem ten_small_exteriors_of_prefix {P C D : Finset ℕ} {x L : ℕ}
    (hCD : C ⊆ D) (hDP : D ⊆ P) (hCard : D.card = C.card + 9)
    (hx : x ∈ P \ D) (hxSmall : x < L) (hSmall : ∀ p ∈ D \ C, p < L)
    (hPrefixWeight : (∑ p ∈ D \ C, padicValNat 2 (p + 1)) ≤ 708)
    (hxWeight : padicValNat 2 (x + 1) ≤ 98) :
    ∃ U ⊆ P \ C, U.card = 10 ∧ (∀ p ∈ U, p < L) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 806 := by
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  have hxT : x ∈ P \ C := Finset.mem_sdiff.mpr ⟨hxP, fun h => hxOut (hCD h)⟩
  have hSub : D \ C ⊆ P \ C := by
    intro p hp
    obtain ⟨hpD, hpOut⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨hDP hpD, hpOut⟩
  have hxNot : x ∉ D \ C := fun h => hxOut (Finset.mem_sdiff.mp h).1
  refine ⟨insert x (D \ C), Finset.insert_subset hxT hSub, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hxNot, Finset.card_sdiff_of_subset hCD, hCard]
    omega
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | haD
    · exact hxSmall
    · exact hSmall a haD
  · rw [Finset.sum_insert hxNot]
    omega

/-- Four large exteriors make the certified twelve-exterior prefix cuts
applicable in the far fourteen-exterior window when the binary half-exponent is composite. -/
theorem far_fourteen_composite_tenth_bound {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he382 : 382 ≤ n.factorization 11)
    (hNotPrime : ¬ (padicValNat 2 n / 2).Prime) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ C
    T.card ≤ 14 → ∃ U ⊆ T, U.card = 10 ∧ (∀ p ∈ U, p < 52 * 10 ^ 28) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 806 := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  let T := P \ C
  change T.card ≤ 14 → _
  intro hCount
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨H, hH, hHCard, hHBig⟩ :=
    core45_four_large_exteriors_of_composite_binary_half h hS hm4 he4 hb hCore he382 hNotPrime hCount
  have hHAfter {D : Finset ℕ} (hSmall : ∀ p ∈ D \ C, p < 10 ^ 39) : H ⊆ P \ D := by
    intro p hp
    obtain ⟨hpP, hpNotC⟩ := Finset.mem_sdiff.mp (hH hp)
    exact Finset.mem_sdiff.mpr ⟨hpP, fun hpD =>
      (hSmall p (Finset.mem_sdiff.mpr ⟨hpD, hpNotC⟩)).not_ge (hHBig p hp)⟩
  have hTail (D : Finset ℕ) (j L : ℕ) (hDP : D ⊆ P) (hDC : D.card = C.card + j)
      (hSmall : ∀ p ∈ D \ C, p < 10 ^ 39) (hL : 0 < L) (hLHi : L ≤ 10 ^ 30)
      (hFloor : ∀ p ∈ P \ D, L ≤ p) :
      (∏ p ∈ P \ D, W p) ≤ W L ^ (12 - j) := by
    have hSizeC : T.card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCoreP
    have hSizeD := Finset.card_sdiff_add_card_eq_card hDP
    have hRemain : (P \ D).card ≤ (12 - j) + 2 := by omega
    exact abundance_tail_le_pow_of_four_large (hHAfter hSmall) hHCard hRemain hHBig hL hLHi hFloor
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy,
    hPair, hrList, hsList, htList, huList, hvList, hwList, hsFloor, htFloor, huFloor,
    hpq, hqr, hrs, hst, htu, huv, hvw, hwy, htHi, huHi, hvHi, hwHi, hyHi,
    hFirst, hSecond, hThird, hFourth, hFifth, hSixth, hSeventh, hEighth, hNinth,
    hwEligible, hyShape, _, hyCoreSupport⟩ :=
      refined_far_nine_of_tail_cap h hS hm4 he4 hb hCore hAbsent hTail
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
  have hAppendSmall {D : Finset ℕ} {z : ℕ}
      (hOld : ∀ a ∈ D \ C, a ≤ y) (hz : z ≤ y) :
      ∀ a ∈ insert z D \ C, a ≤ y := by
    intro a ha
    obtain ⟨haIn, haOut⟩ := Finset.mem_sdiff.mp ha
    rcases Finset.mem_insert.mp haIn with rfl | haD
    · exact hz
    · exact hOld a (Finset.mem_sdiff.mpr ⟨haD, haOut⟩)
  have hVy := hvw.trans hwy
  have hUy := huv.trans hVy
  have hTy := htu.trans hUy
  have hSy := hst.trans hTy
  have hRy := hrs.trans hSy
  have hQy := hqr.trans hRy
  have hPy := hpq.trans hQy
  have hSmall0 : ∀ a ∈ C \ C, a ≤ y := by simp
  have hSmall1 : ∀ a ∈ D1 \ C, a ≤ y := hAppendSmall hSmall0 hPy.le
  have hSmall2 : ∀ a ∈ D2 \ C, a ≤ y := hAppendSmall hSmall1 hQy.le
  have hSmall3 : ∀ a ∈ D3 \ C, a ≤ y := hAppendSmall hSmall2 hRy.le
  have hSmall4 : ∀ a ∈ D4 \ C, a ≤ y := hAppendSmall hSmall3 hSy.le
  have hSmall5 : ∀ a ∈ D5 \ C, a ≤ y := hAppendSmall hSmall4 hTy.le
  have hSmall6 : ∀ a ∈ D6 \ C, a ≤ y := hAppendSmall hSmall5 hUy.le
  have hSmall7 : ∀ a ∈ D7 \ C, a ≤ y := hAppendSmall hSmall6 hVy.le
  have hSmall8 : ∀ a ∈ D8 \ C, a ≤ y := hAppendSmall hSmall7 hwy.le
  have hSmall9 : ∀ a ∈ D9 \ C, a ≤ y := hAppendSmall hSmall8 le_rfl
  have hy30 : y ≤ 10 ^ 30 := hyHi.le.trans (by decide)
  have hy39 : y < 10 ^ 39 := hyHi.trans_le (by decide)
  have hFeasible {D : Finset ℕ} {R : ℕ × ℕ} {x j : ℕ}
      (hDP : D ⊆ P) (hDC : D.card = C.card + j) (hSmall : ∀ a ∈ D \ C, a ≤ y)
      (hx : 0 < x) (hxy : x ≤ y) (hFloor : ∀ z ∈ P \ D, x ≤ z)
      (hRatio : (∏ z ∈ D, W z) = (R.1 : ℚ) / R.2) :
      tenPrefixFeasible R x (12 - j) := by
    have hRaw := core_prod_lt_two hP E hDP
    have hUpper := abundance_upper_of_tail_bound hm he hDP hAbundance
      (hTail D j x hDP hDC (fun p hp => (hSmall p hp).trans_lt hy39) hx
        (hxy.trans hy30) hFloor)
    rw [hRatio] at hRaw hUpper
    exact ten_prefix_feasible_of_ratios (hDenPos hRatio) hx hRaw hUpper
  have hLater {D : Finset ℕ} {x : ℕ} (hMin : ∀ z ∈ P \ D, x ≤ z) :
      ∀ z ∈ P \ insert x D, x ≤ z := by
    intro z hz
    obtain ⟨hzP, hzOut⟩ := Finset.mem_sdiff.mp hz
    exact hMin z (Finset.mem_sdiff.mpr ⟨hzP, fun hD => hzOut (Finset.mem_insert_of_mem hD)⟩)
  have hF1 : tenPrefixFeasible R1 p 11 :=
    hFeasible hD1P hD1Card hSmall1 hpPos hPy.le (hLater hFirst) hRatio1
  have hF2 : tenPrefixFeasible R2 q 10 :=
    hFeasible hD2P hD2Card hSmall2 hqPos hQy.le (hLater hSecond) hRatio2
  have hF3 : tenPrefixFeasible R3 r 9 :=
    hFeasible hD3P hD3Card hSmall3 hrPos hRy.le (hLater hThird) hRatio3
  have hF4 : tenPrefixFeasible R4 s 8 :=
    hFeasible hD4P hD4Card hSmall4 hsPos hSy.le (hLater hFourth) hRatio4
  have hF5 : tenPrefixFeasible R5 t 7 :=
    hFeasible hD5P hD5Card hSmall5 htPos hTy.le (hLater hFifth) hRatio5
  have hF6 : tenPrefixFeasible R6 u 6 :=
    hFeasible hD6P hD6Card hSmall6 huPos hUy.le (hLater hSixth) hRatio6
  have hF7 : tenPrefixFeasible R7 v 5 :=
    hFeasible hD7P hD7Card hSmall7 hvPos hVy.le (hLater hSeventh) hRatio7
  have hF8 : tenPrefixFeasible R8 w 4 :=
    hFeasible hD8P hD8Card hSmall8 hwPos hwy.le (hLater hEighth) hRatio8
  have hF9 : tenPrefixFeasible R9 y 3 :=
    hFeasible hD9P hD9Card hSmall9 hyPos le_rfl (hLater hNinth) hRatio9
  have hChecks := twelve_prefix_checks hb hPair hrList hsList htList huList hvList hwList hyList hsFloor
    hqr hrs hst htu huv hvw hwy htHi huHi hvHi hyHi hDisjoint hvEligible hwEligible hyEligible
    hF1 hF2 hF3 hF4 hF5 hF6 hF7 hF8 hF9
  have hNonempty : (P \ D9).Nonempty := by
    have hHNE : H.Nonempty := Finset.card_pos.mp (by rw [hHCard]; decide)
    obtain ⟨p, hp⟩ := hHNE
    exact ⟨p, hHAfter (fun a ha => (hSmall9 a ha).trans_lt hy39) hp⟩
  let x := (P \ D9).min' hNonempty
  have hx : x ∈ P \ D9 := (P \ D9).min'_mem hNonempty
  let L : ℕ := 52 * 10 ^ 28
  have hxHi : x < L := by
    by_contra! hFloor
    have hBound := hTail D9 9 L hD9P hD9Card
      (fun a ha => (hSmall9 a ha).trans_lt hy39) (by decide) (by decide)
      (fun a ha => hFloor.trans ((P \ D9).min'_le a ha))
    have hUpper := abundance_upper_of_tail_bound hm he hD9P hAbundance hBound
    rw [hRatio9] at hUpper
    have hUpper' : 2 ≤ seedRatio 382 78 * ((R9.1 : ℚ) / R9.2) * W L * W L * W L := by
      change 2 ≤ seedRatio 382 78 * ((R9.1 : ℚ) / R9.2) * W L ^ 3 at hUpper
      simpa only [pow_three', mul_assoc] using hUpper
    have hContrad := tenth_lt_of_twelve_prefix_checks
      (x := L) (z := L) (Z := L) (hDenPos hRatio9) le_rfl le_rfl hUpper' hChecks
    exact (not_lt_of_ge (show 52 * 10 ^ 28 ≤ L from le_rfl)) hContrad
  have hC9 : C ⊆ D9 := hCSub.trans (Finset.subset_insert y D8)
  have hyL : y < L := hyHi.trans_le (by decide)
  let v₂ (a : ℕ) := padicValNat 2 (a + 1)
  have hsHi : s < 4700000000000000000000 := (Finset.mem_filter.mp hsList).2.2
  have hsCap : (4700000000000000000000 : ℕ) < 2 ^ (71 + 1) := by decide +kernel
  have hVs := binary_weight_le_of_bound hsHi hsCap
  have hVr := binary_weight_le_of_bound (hrs.trans hsHi) hsCap
  have hVq := binary_weight_le_of_bound ((hqr.trans hrs).trans hsHi) hsCap
  have hVp := binary_weight_le_of_bound ((hpq.trans (hqr.trans hrs)).trans hsHi) hsCap
  have hVt := binary_weight_le_of_bound htHi (k := 76) (by decide +kernel)
  have hVu := binary_weight_le_of_bound huHi (k := 80) (by decide +kernel)
  have hVv := binary_weight_le_of_bound hvHi (k := 86) (by decide +kernel)
  have hVw := binary_weight_le_of_bound hwHi (k := 89) (by decide +kernel)
  have hVyVal := binary_weight_le_of_bound hyHi (k := 93) (by decide +kernel)
  have hVx := binary_weight_le_of_bound hxHi (k := 98) (by decide +kernel)
  have hSum := Finset.sum_sdiff (f := v₂) hC9
  rw [show D9 = insert y D8 from rfl, Finset.sum_insert (show y ∉ D8 from hyOut),
      show D8 = insert w D7 from rfl, Finset.sum_insert (show w ∉ D7 from hwOut),
      show D7 = insert v D6 from rfl, Finset.sum_insert (show v ∉ D6 from hvOut),
      show D6 = insert u D5 from rfl, Finset.sum_insert (show u ∉ D5 from huOut),
      show D5 = insert t D4 from rfl, Finset.sum_insert (show t ∉ D4 from htOut),
      show D4 = insert s D3 from rfl, Finset.sum_insert (show s ∉ D3 from hsOut),
      show D3 = insert r D2 from rfl, Finset.sum_insert (show r ∉ D2 from hrOut),
      show D2 = insert q D1 from rfl, Finset.sum_insert (show q ∉ D1 from hqOut),
      show D1 = insert p C from rfl, Finset.sum_insert (show p ∉ C from hpOut)] at hSum
  have hSum9 : (∑ a ∈ D9 \ C, v₂ a) ≤ 708 := by
    dsimp only [v₂, D9, D8, D7, D6, D5, D4, D3, D2, D1] at hSum ⊢
    omega
  exact ten_small_exteriors_of_prefix hC9 hD9P hD9Card hx hxHi
    (fun a ha => (hSmall9 a ha).trans_lt hyL) hSum9 hVx

end OMA.Erdos1052Z11FarFourteenCompositeTenthBound
