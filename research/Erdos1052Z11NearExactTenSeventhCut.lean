import Erdos1052Z11NearExactTenSixthCandidateCases
import Erdos1052Z11NearExactTenSeventhThresholds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSeventhCut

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
  (nearPrefixProducts remainingCountCutoff minimum_lt_remaining_count_cutoff)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases
  (nearExactTenSixthCandidates near_exact_ten_sixth_exterior_cases)
open OMA.Erdos1052Z11NearExactTenSeventhThresholds (near_exact_ten_seventh_threshold)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open private W from Erdos1052Z11Without240283
open private lt_next mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private card_sdiff_insert_of_mem from Erdos1052Z11NearExactTenPrefixCuts

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

/-- With ten exteriors outside the original core, the seventh prime beyond the
enlarged core is bounded and leaves just two primes to account for. -/
theorem near_exact_ten_base_seventh_cut {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hExact : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card = 10) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      ∃ s ∈ P \ insert r (insert q (insert p D)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p D)))),
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p D))))),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧ u ∈ nearExactTenSixthCandidates b c p q r s t ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧
      p < remainingCountCutoff 9 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 8 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 7 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s]) ∧
      u < remainingCountCutoff 4 (nearPrefixProducts b c [p,q,r,s,t]) ∧ u < 33 * 10 ^ 27 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) ≤ 17 * 10 ^ 28 ∧
      v < remainingCountCutoff 3 (nearPrefixProducts b c [p,q,r,s,t,u]) ∧ v < 52 * 10 ^ 28 ∧
      (P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p D))))))).card = 2 ∧
      (∀ x ∈ P \ D, p ≤ x) ∧ (∀ x ∈ P \ insert p D, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p D), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p D)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p D))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p D)))), u ≤ x) ∧
      ∀ x ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p D))))), v ≤ x := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let D := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList, huList,
    hpq, hqr, hrs, hst, htu, hpCut, hqCut, hrCut, hsCut, htCut, huCut, huBound, hThree,
    hpMin, hqMin, hrMin, hsMin, htMin, huMin⟩ :=
    near_exact_ten_sixth_exterior_cases h hS hm4 he4 hb hCore hc hcD hExact
  let Dp := insert p D
  let Dq := insert q Dp
  let Dr := insert r Dq
  let Ds := insert s Dr
  let Dt := insert t Ds
  let Du := insert u Dt
  let xs : List ℕ := [p,q,r,s,t,u]
  have hDP : D ⊆ P := Finset.insert_subset hcP hCoreP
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
  have hUnion : D ∪ xs.toFinset = Du := by
    ext x
    simp [xs, Du, Dt, Ds, Dr, Dq, Dp, or_left_comm]
  have hDuP : Du ⊆ P := hUnion ▸ Finset.union_subset hDP
    (fun x hx => (Finset.mem_sdiff.mp (hOuter x (List.mem_toFinset.mp hx))).1)
  obtain ⟨hDen, hW0⟩ := near_prefix_products_data hP hb hc hDP hDistinct hOuter
  have hW : (∏ x ∈ Du, W x) =
      ((nearPrefixProducts b c xs).1 : ℚ) / (nearPrefixProducts b c xs).2 := hUnion ▸ hW0
  have hThreshold := near_exact_ten_seventh_threshold hb hc hpList hqList hrList hsList htList huList
    hpCut hqCut hrCut hsCut htCut
  have hCard : (P \ Du).card = 3 := hThree
  have hNE : (P \ Du).Nonempty := Finset.card_pos.mp (hCard.symm ▸ (by decide : 0 < 3))
  let v := (P \ Du).min' hNE
  have hv : v ∈ P \ Du := (P \ Du).min'_mem hNE
  have hvMin (x : ℕ) (hx : x ∈ P \ Du) : v ≤ x := (P \ Du).min'_le x hx
  have hm := (near_count_of_balance hP E hm4 he4 hb hCoreP hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  have hvCut : v < remainingCountCutoff 3 (nearPrefixProducts b c xs) :=
    minimum_lt_remaining_count_cutoff hP E hm he hDuP hThree (by decide) (by decide)
      hv hvMin hDen hW (hThreshold.trans (by decide))
  have hAbsolute : remainingCountCutoff 3 (nearPrefixProducts b c xs) < 52 * 10 ^ 28 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hThreshold 2)) 1).trans_lt
      (by decide : 3 * (17 * 10 ^ 28 + 2) + 1 < 52 * 10 ^ 28)
  have hTwo : (P \ insert v Du).card = 2 :=
    (card_sdiff_insert_of_mem hv).trans (congrArg (fun k : ℕ => k - 1) hThree)
  exact ⟨p,hp,q,hq,r,hr,s,hs,t,ht,u,hu,v,hv,hpList,hqList,hrList,hsList,htList,huList,
    hpq,hqr,hrs,hst,htu,lt_next huMin hv,hpCut,hqCut,hrCut,hsCut,htCut,huCut,huBound,
    hThreshold,hvCut,hvCut.trans hAbsolute,hTwo,hpMin,hqMin,hrMin,hsMin,htMin,huMin,hvMin⟩

end OMA.Erdos1052Z11NearExactTenSeventhCut
