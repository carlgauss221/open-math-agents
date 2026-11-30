import Erdos1052Z11NearExactTwelveBaseCuts
import Erdos1052Z11NearExactTwelveFifthThresholds
import Erdos1052Z11NearExactTwelveSixthSuccessorShapes
import Erdos1052Z11NearFourteenTailCap
import Erdos1052Z11NearEffectiveTailCap
import Erdos1052Z11Core45ElevenExponentCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourteenSixthCut

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11NearFourBounds
  (nearProducts near_products_eq near_weight_eq threshold_lt_of_balance)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTenPrefixCuts
  (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearExactTwelveBaseCuts (near_base_prefix_cuts_with_tail_cap)
open OMA.Erdos1052Z11NearGroupedCountCuts (minimum_lt_grouped_count_cutoff)
open OMA.Erdos1052Z11NearFourteenTailCap (near_fourteen_tail_cap)
open OMA.Erdos1052Z11NearEffectiveTailCap (NearEffectiveTailCap)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11AbundanceTailWithFourLarge (abundance_tail_le_pow_of_large_group)
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open OMA.Erdos1052Z11NearExactTenBaseCount (near_count_sub_after_close)
open OMA.Erdos1052Z11NearExactTwelveFifthThresholds (near_exact_twelve_fifth_threshold)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open private W from Erdos1052Z11Without240283
open OMA.Erdos1052Z11NearExactTwelveSixthSuccessorShapes (near_exact_twelve_sixth_successor_shape)
open private first_floor lt_next mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private card_sdiff_insert_of_mem from Erdos1052Z11NearExactTenPrefixCuts

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

/-- The three large primes in the fourteen-exterior case give the tail
budget also at the larger floor used by the close-profile catalogue. -/
theorem near_fourteen_effective_tail_cap {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 14) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    D ⊆ P ∧ NearEffectiveTailCap P D := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let D := insert c (coreWith2179742219647188991 b)
  change D ⊆ P ∧ NearEffectiveTailCap P D
  obtain ⟨hDP, H, hH, hHCard, hBig, _⟩ :=
    near_fourteen_tail_cap h hS hm4 he4 hb hCore hc hcD he382 hCount
  have hcP : c ∈ P := hDP (Finset.mem_insert_self c _)
  have hShift : (P \ D).card + 1 = (P \ coreWith2179742219647188991 b).card :=
    near_count_sub_after_close hb hc hcP
  have hDCount : (P \ D).card + D.card = P.card := Finset.card_sdiff_add_card_eq_card hDP
  change (P \ coreWith2179742219647188991 b).card ≤ 14 at hCount
  refine ⟨hDP, ?_⟩
  intro A j L _ hAP hACard hSmall hL hLHi hFloor
  change A ⊆ P at hAP
  change A.card = D.card + j at hACard
  have hHOut : H ⊆ P \ A := by
    intro p hp
    obtain ⟨hpP, hpD⟩ := Finset.mem_sdiff.mp (hH hp)
    exact Finset.mem_sdiff.mpr ⟨hpP, fun hpA =>
      (hSmall p (Finset.mem_sdiff.mpr ⟨hpA, hpD⟩)).not_ge (hBig p hp)⟩
  have hACount : (P \ A).card + A.card = P.card := Finset.card_sdiff_add_card_eq_card hAP
  have hRest : (P \ A).card ≤ (11 - j) + 2 := by omega
  refine abundance_tail_le_pow_of_large_group hHOut (by omega) hRest hBig
    (by decide) hL hFloor ?_
  rw [hHCard]
  exact (by decide +kernel : W (10 ^ 39) ^ 3 ≤ W (10 ^ 38)).trans
    (weight_antitone_of_pos hL hLHi)

/-- The effective tail budget gives the sixth-prime cutoff and the
successor forms independently of the total number of exterior primes. -/
theorem near_fourteen_sixth_cut_of_tail_cap {n b c k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ k)
    (hDP : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      insert c (coreWith2179742219647188991 b) ⊆ P)
    (hTail : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      NearEffectiveTailCap P (insert c (coreWith2179742219647188991 b))) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      ∃ s ∈ P \ insert r (insert q (insert p D)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p D)))),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧
      p < remainingCountCutoff 11 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 10 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 9 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r,s]) ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]) ≤ 8 * 10 ^ 27 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]) < u ∧
      u < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r,s,t]) ∧ u < 481 * 10 ^ 26 ∧
      ((∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 95 ∧ j ≤ 27 ∧ F ⊆ availableFactors b c ∧
        F.card ≤ 3 ∧ u + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
        (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 30 ∧ j ≤ 8 ∧ d ∈ ([p,q,r,s,t] : List ℕ).toFinset ∧
          u + 1 = 2 ^ a * 11 ^ j * d)) ∧
      (P \ insert u (insert t (insert s (insert r (insert q (insert p D)))))).card ≤ k - 7 ∧
      (∀ x ∈ P \ D, p ≤ x) ∧ (∀ x ∈ P \ insert p D, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p D), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p D)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p D))), t ≤ x) ∧
      ∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p D)))), u ≤ x := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let D := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  change D ⊆ P at hDP
  change NearEffectiveTailCap P D at hTail
  change (P \ coreWith2179742219647188991 b).card ≤ k at hCount
  have hcP : c ∈ P := hDP (Finset.mem_insert_self c (coreWith2179742219647188991 b))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList, hpq, hqr, hrs,
      hst, hpCut, hqCut, hrCut, hsCut, htCut, hpHi, hqHi, hrHi, hsHi, htHi,
      hpMin, hqMin, hrMin, hsMin, htMin⟩ :=
    near_base_prefix_cuts_with_tail_cap h hS hm4 he4 hb hCore hc hcD
      (fun A j L hDA hAP hCard hSmall hL hLHi hFloor =>
        hTail A j L hDA hAP hCard hSmall hL (hLHi.trans (by decide)) hFloor)
  let Dp := insert p D
  let Dq := insert q Dp
  let Dr := insert r Dq
  let Ds := insert s Dr
  let Dt := insert t Ds
  let xs : List ℕ := [p,q,r,s,t]
  have hDp : D ⊆ Dp := Finset.subset_insert p D
  have hDq : D ⊆ Dq := hDp.trans (Finset.subset_insert q Dp)
  have hDr : D ⊆ Dr := hDq.trans (Finset.subset_insert r Dq)
  have hDs : D ⊆ Ds := hDr.trans (Finset.subset_insert s Dr)
  have hOuter (x : ℕ) (hx : x ∈ xs) : x ∈ P \ D := by
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hp
    · exact mem_base_tail hDp hq
    · exact mem_base_tail hDq hr
    · exact mem_base_tail hDr hs
    · exact mem_base_tail hDs ht
  have hDistinct : xs.Nodup := by
    simp [xs]
    omega
  have hUnion : D ∪ xs.toFinset = Dt := by
    ext x
    simp [xs, Dt, Ds, Dr, Dq, Dp, or_left_comm]
  have hDtP : Dt ⊆ P := hUnion ▸ Finset.union_subset hDP
    (fun x hx => (Finset.mem_sdiff.mp (hOuter x (List.mem_toFinset.mp hx))).1)
  obtain ⟨hDen, hW0⟩ := near_prefix_products_data hP hb hc hDP hDistinct hOuter
  have hW : (∏ x ∈ Dt, W x) =
      ((nearPrefixProducts b c xs).1 : ℚ) / (nearPrefixProducts b c xs).2 := hUnion ▸ hW0
  have hT := near_exact_twelve_fifth_threshold hb hc hpList hqList hrList hsList htList
  have hDtContains : D ⊆ Dt := hDs.trans (Finset.subset_insert t Ds)
  have hDtCard : Dt.card = D.card + 5 := by
    change (insert t (insert s (insert r (insert q (insert p D))))).card = _
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp ht).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hs).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hr).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hq).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hp).2]
  have hDtSmall : ∀ a ∈ Dt \ D, a < 10 ^ 39 := by
    intro a ha
    obtain ⟨haDt, haD⟩ := Finset.mem_sdiff.mp ha
    rw [← hUnion] at haDt
    have hMem := List.mem_toFinset.mp ((Finset.mem_union.mp haDt).resolve_left haD)
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl <;> omega
  have hCountAfter : (P \ Dt).card + 6 = (P \ coreWith2179742219647188991 b).card := by
    have hShift : (P \ D).card + 1 = (P \ coreWith2179742219647188991 b).card :=
      near_count_sub_after_close hb hc hcP
    have hBase : (P \ D).card + D.card = P.card := Finset.card_sdiff_add_card_eq_card hDP
    have hCurrent : (P \ Dt).card + Dt.card = P.card := Finset.card_sdiff_add_card_eq_card hDtP
    omega
  have hNE : (P \ Dt).Nonempty := by
    have hCountLo := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).1
    change 14 ≤ (P \ coreWith2179742219647188991 b).card at hCountLo
    exact Finset.card_pos.mp (by omega)
  obtain ⟨u, hu, huMin⟩ : ∃ u ∈ P \ Dt, ∀ a ∈ P \ Dt, u ≤ a :=
    ⟨(P \ Dt).min' hNE, (P \ Dt).min'_mem hNE, fun a ha => (P \ Dt).min'_le a ha⟩
  have hm := (near_count_of_balance hP E hm4 he4 hb hCoreP hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  have hAbsolute : remainingCountCutoff 6 (nearPrefixProducts b c xs) < 481 * 10 ^ 26 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.add_le_add_right hT 2)) 1).trans_lt
      (by decide : 6 * (8 * 10 ^ 27 + 2) + 1 < 481 * 10 ^ 26)
  have hLPos : 0 < remainingCountCutoff 6 (nearPrefixProducts b c xs) := by
    unfold remainingCountCutoff
    omega
  have huCut : u < remainingCountCutoff 6 (nearPrefixProducts b c xs) :=
    minimum_lt_grouped_count_cutoff hP E hm he hDtP (by decide) (by decide)
      hu huMin hDen hW (hT.trans (by decide))
      (hTail Dt 5 _ hDtContains hDtP hDtCard hDtSmall hLPos
        (hAbsolute.le.trans (by decide : 481 * 10 ^ 26 ≤ 10 ^ 38)))
  have hAbundance := abundance_eq_of_balance hP E
  have hDen0 : 0 < (nearProducts b c).2 := by
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun x hx => (hP x (hDP hx)).1.pos
  have hpPos := (hP p (Finset.mem_sdiff.mp hp).1).1.pos
  have huPos := (hP u (Finset.mem_sdiff.mp hu).1).1.pos
  have hpThreshold := threshold_lt_of_balance hDP hp hpPos hDen0
    (near_weight_eq hb hc hP hDP) hAbundance
  have huThreshold := threshold_lt_of_balance hDtP hu huPos hDen hW hAbundance
  have hU : xs.toFinset ⊆ P \ D := fun x hx => hOuter x (List.mem_toFinset.mp hx)
  have hFloors (d : ℕ) (hd : d ∈ xs.toFinset) : 41000000000000000000 ≤ d :=
    ((first_floor hb hc).trans_lt hpThreshold).le.trans (hpMin d (hU hd))
  have huHi := huCut.trans hAbsolute
  have hShape := near_exact_twelve_sixth_successor_shape hP E hm4 he4 hb hc
    hDP hU hFloors (hUnion.symm ▸ hu) (hUnion.symm ▸ huMin) huHi
  have hTailCard : (P \ insert u Dt).card ≤ k - 7 := by
    rw [card_sdiff_insert_of_mem hu]
    omega
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, lt_next htMin hu, hpCut, hqCut, hrCut, hsCut, htCut, hT, huThreshold, huCut, huHi, hShape,
    hTailCard, hpMin, hqMin, hrMin, hsMin, htMin, huMin⟩

/-- With at most fourteen simple primes outside the original core and a close
prime present, the sixth minimum beyond the enlarged core is below 4.81e28. -/
theorem near_fourteen_sixth_cut {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (he382 : 382 ≤ n.factorization 11)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 14) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      ∃ s ∈ P \ insert r (insert q (insert p D)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p D)))),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧
      p < remainingCountCutoff 11 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 10 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 9 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r,s]) ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]) ≤ 8 * 10 ^ 27 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]) < u ∧
      u < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r,s,t]) ∧ u < 481 * 10 ^ 26 ∧
      ((∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 95 ∧ j ≤ 27 ∧ F ⊆ availableFactors b c ∧
        F.card ≤ 3 ∧ u + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
        (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 30 ∧ j ≤ 8 ∧ d ∈ ([p,q,r,s,t] : List ℕ).toFinset ∧
          u + 1 = 2 ^ a * 11 ^ j * d)) ∧
      (P \ insert u (insert t (insert s (insert r (insert q (insert p D)))))).card ≤ 7 ∧
      (∀ x ∈ P \ D, p ≤ x) ∧ (∀ x ∈ P \ insert p D, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p D), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p D)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p D))), t ≤ x) ∧
      ∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p D)))), u ≤ x := by
  obtain ⟨hDP, hTail⟩ := near_fourteen_effective_tail_cap h hS hm4 he4 hb hCore hc hcD he382 hCount
  exact near_fourteen_sixth_cut_of_tail_cap h hS hm4 he4 hb hCore hc hcD hCount hDP hTail

#print axioms near_fourteen_effective_tail_cap
#print axioms near_fourteen_sixth_cut_of_tail_cap
#print axioms near_fourteen_sixth_cut

end OMA.Erdos1052Z11NearFourteenSixthCut
