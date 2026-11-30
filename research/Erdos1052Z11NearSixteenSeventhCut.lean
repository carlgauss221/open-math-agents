import Erdos1052Z11NearSixteenSixthCut
import Erdos1052Z11NearExactTwelveSeventhThresholds
import Erdos1052Z11NearExactTwelveSixthCandidateCases
import Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes
import Erdos1052Z11NearSixteenTailCap
import Erdos1052Z11NearGroupedCountCuts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenSeventhCut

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
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases
  (nearExactTwelveSixthCandidates sixth_candidate_memberships_of_cut)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases (nearExactTenSixthCandidates)
open OMA.Erdos1052Z11NearSixteenSixthCut (near_sixteen_sixth_cut)
open OMA.Erdos1052Z11NearExactTenPrefixCuts
  (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearSixteenTailCap (near_sixteen_tail_cap)
open OMA.Erdos1052Z11NearGroupedCountCuts (minimum_lt_grouped_count_cutoff_at_twelve)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearExactTwelveSeventhThresholds (near_exact_twelve_seventh_threshold)
open OMA.Erdos1052Z11NearSixteenSeventhEighthSuccessorShapes (near_sixteen_seventh_successor_shape)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open private W from Erdos1052Z11Without240283
open private first_floor lt_next mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private card_sdiff_insert_of_mem remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

/-- With at most sixteen simple primes outside the original core and a close prime,
the seventh minimum beyond the enlarged core is below 1.191e30. -/
theorem near_sixteen_seventh_cut {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (he382 : 382 ≤ n.factorization 11)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 16) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      ∃ s ∈ P \ insert r (insert q (insert p D)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p D)))),
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p D))))),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧
      (u < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r,s,t]) →
        u ∈ nearExactTwelveSixthCandidates b c p q r s t) ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧
      p < remainingCountCutoff 13 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 12 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 11 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 10 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 9 (nearPrefixProducts b c [p,q,r,s]) ∧
      u < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r,s,t]) ∧ u < 641 * 10 ^ 26 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]) < u ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) ≤ 17 * 10 ^ 28 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) < v ∧
      v < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r,s,t,u]) ∧ v < 1191 * 10 ^ 27 ∧
      ((∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 99 ∧ j ≤ 28 ∧ F ⊆ availableFactors b c ∧
        F.card ≤ 3 ∧ v + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
        (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 34 ∧ j ≤ 9 ∧ d ∈ ([p,q,r,s,t,u] : List ℕ).toFinset ∧
          v + 1 = 2 ^ a * 11 ^ j * d) ∨
        (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 5 ∧ j ≤ 1 ∧ d ∈ ([p,q,r,s,t,u] : List ℕ).toFinset ∧
          f ∈ availableFactors b c ∧ f ≤ 3429742051 ∧ v + 1 = 2 ^ a * 11 ^ j * d * f)) ∧
      (P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p D))))))).card ≤ 8 ∧
      (∀ x ∈ P \ D, p ≤ x) ∧ (∀ x ∈ P \ insert p D, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p D), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p D)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p D))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p D)))), u ≤ x) ∧
      ∀ x ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p D))))), v ≤ x := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let D := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hDP, G, hG, hGCard, hGBig, hTail⟩ :=
    near_sixteen_tail_cap h hS hm4 he4 hb hCore hc hcD he382 hCount
  have hcP : c ∈ P := hDP (Finset.mem_insert_self c (coreWith2179742219647188991 b))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, htu, hpCut, hqCut, hrCut, hsCut, htCut, hT5, huThreshold, huCut, huHi,
    huShape, hNine, hpMin, hqMin, hrMin, hsMin, htMin, huMin⟩ :=
    near_sixteen_sixth_cut h hS hm4 he4 hb hCore hc hcD he382 hCount
  let R := nearPrefixProducts b c [p,q,r,s,t]
  have hMembership (huSmall : u < remainingCountCutoff 6 R) :
      u ∈ nearExactTwelveSixthCandidates b c p q r s t ∧
        (u < remainingCountCutoff 4 R → u ∈ nearExactTenSixthCandidates b c p q r s t) := by
    have huSmallAbs : u < 481 * 10 ^ 26 :=
      (huSmall.trans_le (remaining_count_cutoff_mono (k := 6) hT5)).trans
        (by decide : 6 * (8 * 10 ^ 27 + 2) + 1 < 481 * 10 ^ 26)
    exact sixth_candidate_memberships_of_cut h hS hm4 he4 hb hCore hc hcD
      hpq hqr hrs hst htu hp hq hr hs ht hu hpMin huMin hT5 huThreshold huSmall huSmallAbs huShape
  have huOld (huSmall : u < remainingCountCutoff 4 R) : u ∈ nearExactTenSixthCandidates b c p q r s t := by
    have hLe : remainingCountCutoff 4 R ≤ remainingCountCutoff 6 R :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide : 4 ≤ 6)) 1
    exact (hMembership (huSmall.trans_le hLe)).2 huSmall
  let Dp := insert p D
  let Dq := insert q Dp
  let Dr := insert r Dq
  let Ds := insert s Dr
  let Dt := insert t Ds
  let Du := insert u Dt
  let xs : List ℕ := [p,q,r,s,t,u]
  let U := xs.toFinset
  have hDp : D ⊆ Dp := Finset.subset_insert p D
  have hDq : D ⊆ Dq := hDp.trans (Finset.subset_insert q Dp)
  have hDr : D ⊆ Dr := hDq.trans (Finset.subset_insert r Dq)
  have hDs : D ⊆ Ds := hDr.trans (Finset.subset_insert s Dr)
  have hDt : D ⊆ Dt := hDs.trans (Finset.subset_insert t Ds)
  have hOuter (x : ℕ) (hx : x ∈ xs) : x ∈ P \ D := by
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp
    · exact mem_base_tail hDp hq
    · exact mem_base_tail hDq hr
    · exact mem_base_tail hDr hs
    · exact mem_base_tail hDs ht
    · exact mem_base_tail hDt hu
  have hDistinct : xs.Nodup := by
    simp [xs]
    omega
  have hUnion : D ∪ U = Du := by
    ext x
    simp [U, xs, Du, Dt, Ds, Dr, Dq, Dp, or_left_comm]
  have hU : U ⊆ P \ D := fun x hx => hOuter x (List.mem_toFinset.mp hx)
  have hDuP : Du ⊆ P := hUnion ▸ Finset.union_subset hDP
    (fun x hx => (Finset.mem_sdiff.mp (hU hx)).1)
  obtain ⟨hDen, hW0⟩ := near_prefix_products_data hP hb hc hDP hDistinct hOuter
  have hW : (∏ x ∈ Du, W x) = ((nearPrefixProducts b c xs).1 : ℚ) / (nearPrefixProducts b c xs).2 :=
    hUnion ▸ hW0
  have hT := near_exact_twelve_seventh_threshold hb hc hpList hqList hrList hsList htList htu huOld
  have hDuContains : D ⊆ Du := hDt.trans (Finset.subset_insert u Dt)
  have hDuCard : Du.card = D.card + 6 := by
    change (insert u (insert t (insert s (insert r (insert q (insert p D)))))).card = _
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hu).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp ht).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hs).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hr).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hq).2,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hp).2]
  have hDuSmall : ∀ a ∈ Du \ D, a < 10 ^ 32 := by
    intro a ha
    obtain ⟨haDu, haD⟩ := Finset.mem_sdiff.mp ha
    rw [← hUnion] at haDu
    have hMem := List.mem_toFinset.mp ((Finset.mem_union.mp haDu).resolve_left haD)
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hNE : (P \ Du).Nonempty := by
    have hGNE : G.Nonempty := Finset.card_pos.mp (by rw [hGCard]; decide)
    obtain ⟨a, ha⟩ := hGNE
    obtain ⟨haP, haOut⟩ := Finset.mem_sdiff.mp (hG ha)
    exact ⟨a, Finset.mem_sdiff.mpr ⟨haP, fun haDu =>
      (hDuSmall a (Finset.mem_sdiff.mpr ⟨haDu, haOut⟩)).not_ge (hGBig a ha)⟩⟩
  let v := (P \ Du).min' hNE
  have hv : v ∈ P \ Du := (P \ Du).min'_mem hNE
  have hvMin (x : ℕ) (hx : x ∈ P \ Du) : v ≤ x := (P \ Du).min'_le x hx
  have hm := (near_count_of_balance hP E hm4 he4 hb hCoreP hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  have hAbsolute : remainingCountCutoff 7 (nearPrefixProducts b c xs) < 1191 * 10 ^ 27 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 7 (Nat.add_le_add_right hT 2)) 1).trans_lt
      (by decide : 7 * (17 * 10 ^ 28 + 2) + 1 < 1191 * 10 ^ 27)
  have hLPos : 0 < remainingCountCutoff 7 (nearPrefixProducts b c xs) := by
    unfold remainingCountCutoff
    omega
  have hvCut : v < remainingCountCutoff 7 (nearPrefixProducts b c xs) :=
    minimum_lt_grouped_count_cutoff_at_twelve hP E hm he hDuP (by decide) (by decide)
      hv hvMin hDen hW (hT.trans (by decide))
      (hTail Du 6 _ hDuContains hDuP hDuCard hDuSmall hLPos
        (hAbsolute.le.trans (by decide : 1191 * 10 ^ 27 ≤ 2 * 10 ^ 31)))
  have hvHi := hvCut.trans hAbsolute
  have hAbundance := abundance_eq_of_balance hP E
  have hDen0 : 0 < (nearProducts b c).2 := by
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun x hx => (hP x (hDP hx)).1.pos
  have hpPos := (hP p (Finset.mem_sdiff.mp hp).1).1.pos
  have hvPos := (hP v (Finset.mem_sdiff.mp hv).1).1.pos
  have hpThreshold := threshold_lt_of_balance hDP hp hpPos hDen0
    (near_weight_eq hb hc hP hDP) hAbundance
  have hvThreshold := threshold_lt_of_balance hDuP hv hvPos hDen hW hAbundance
  have hFloors (d : ℕ) (hd : d ∈ U) : 41000000000000000000 ≤ d :=
    ((first_floor hb hc).trans_lt hpThreshold).le.trans (hpMin d (hU hd))
  have hShape := near_sixteen_seventh_successor_shape hP E hm4 he4 hb hc hDP
    hU hFloors (hUnion.symm ▸ hv) (hUnion.symm ▸ hvMin) hvHi
  have hEight : (P \ insert v Du).card ≤ 8 := by
    have hCard : (P \ Du).card ≤ 9 := hNine
    rw [card_sdiff_insert_of_mem hv]
    omega
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, hpList, hqList, hrList, hsList,
    htList, fun hU => (hMembership hU).1, hpq, hqr, hrs, hst, htu, lt_next huMin hv, hpCut, hqCut, hrCut, hsCut, htCut,
    huCut, huHi, huThreshold, hT, hvThreshold, hvCut, hvHi, hShape, hEight, hpMin, hqMin, hrMin, hsMin,
    htMin, huMin, hvMin⟩

end OMA.Erdos1052Z11NearSixteenSeventhCut
