import Erdos1052Z11NearExactTenSixthSupport
import Erdos1052Z11NearExactTenSixthThresholds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSixthCut

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTenPrefixCuts
  (nearPrefixProducts remainingCountCutoff minimum_lt_remaining_count_cutoff near_exact_ten_prefix_cuts)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearExactTenSixthThresholds (near_exact_ten_sixth_threshold)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open private W from Erdos1052Z11Without240283
open private lt_next mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private card_sdiff_insert_of_mem from Erdos1052Z11NearExactTenPrefixCuts

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

/-- In the exactly-ten case, the sixth minimum is bounded and four primes remain after it. -/
theorem near_exact_ten_sixth_cut {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hExact : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ insert c (coreWith2179742219647188991 b)).card = 10) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      ∃ s ∈ P \ insert r (insert q (insert p D)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p D)))),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧
      p < remainingCountCutoff 10 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 9 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 8 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r,s]) ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]) ≤ 8 * 10 ^ 27 ∧
      u < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s,t]) ∧ u < 41 * 10 ^ 27 ∧
      (P \ insert u (insert t (insert s (insert r (insert q (insert p D)))))).card = 4 ∧
      (∀ x ∈ P \ D, p ≤ x) ∧ (∀ x ∈ P \ insert p D, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p D), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p D)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p D))), t ≤ x) ∧
      ∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p D)))), u ≤ x := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let D := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList, hpq, hqr, hrs,
      hst, hpCut, hqCut, hrCut, hsCut, htCut, _, _, _, _, _, hFive, hpMin, hqMin, hrMin, hsMin, htMin⟩ :=
    near_exact_ten_prefix_cuts h hS hm4 he4 hb hCore hc hcD hExact
  let Dp := insert p D
  let Dq := insert q Dp
  let Dr := insert r Dq
  let Ds := insert s Dr
  let Dt := insert t Ds
  let xs : List ℕ := [p,q,r,s,t]
  have hDP : D ⊆ P := Finset.insert_subset hcP hCoreP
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
  have hT := near_exact_ten_sixth_threshold hb hc hpList hqList hrList hsList htList
    hpCut hqCut hrCut hsCut
  have hCard : (P \ Dt).card = 5 := hFive
  have hNE : (P \ Dt).Nonempty := Finset.card_pos.mp (hCard.symm ▸ (by decide : 0 < 5))
  let u := (P \ Dt).min' hNE
  have hu : u ∈ P \ Dt := (P \ Dt).min'_mem hNE
  have huMin (x : ℕ) (hx : x ∈ P \ Dt) : u ≤ x := (P \ Dt).min'_le x hx
  have hm := (near_count_of_balance hP E hm4 he4 hb hCoreP hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  have huCut : u < remainingCountCutoff 5 (nearPrefixProducts b c xs) :=
    minimum_lt_remaining_count_cutoff hP E hm he hDtP hFive (by decide) (by decide)
      hu huMin hDen hW (hT.trans (by decide))
  have hAbsolute : remainingCountCutoff 5 (nearPrefixProducts b c xs) < 41 * 10 ^ 27 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.add_le_add_right hT 2)) 1).trans_lt
      (by decide : 5 * (8 * 10 ^ 27 + 2) + 1 < 41 * 10 ^ 27)
  have hFour : (P \ insert u Dt).card = 4 :=
    (card_sdiff_insert_of_mem hu).trans (congrArg (fun k : ℕ => k - 1) hFive)
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, lt_next htMin hu, hpCut, hqCut, hrCut, hsCut, htCut, hT, huCut,
    huCut.trans hAbsolute, hFour, hpMin, hqMin, hrMin, hsMin, htMin, huMin⟩

end OMA.Erdos1052Z11NearExactTenSixthCut
