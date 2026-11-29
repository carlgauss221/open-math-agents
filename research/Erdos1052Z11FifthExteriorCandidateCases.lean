import Erdos1052Z11FifthSupplyingCases
import Erdos1052Z11FifthCoreSieve
import Erdos1052Z11FifthCorePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FifthExteriorCandidateCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthSourceSieve (fifthSourcePairs)
open OMA.Erdos1052Z11FifthSupplyingCases (far_fifth_supplying_cases fifth_source_pair_primality)
open OMA.Erdos1052Z11FifthCoreMultiplier (shape_in_fifth_multipliers)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreCandidates fifthCoreFloor fifth_core_candidate_cases)
open OMA.Erdos1052Z11FifthCorePrimes (fifthCorePrimes prime_of_mem_fifthCorePrimes)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private W from Erdos1052Z11Without240283
open private free free_data from Erdos1052Z11Core45FarSieveData
open private coreWeight core_weight_eq disjointSuccessors from Erdos1052Z11FourthPrefixGapSieve
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private core_prod_lt_two from Erdos1052Z11FifthExteriorAfterCore45

set_option maxRecDepth 19000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 512

/-- The four ordered primes cannot all fit in the smallest window and meet the abundance bound. -/
theorem fourth_floor_of_prefix {b p q r s : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b) (hrList : r ∈ secondCandidates b)
    (hsList : s ∈ shortFourthCandidates b) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hUnique : ∀ c ∈ free b, ∀ x ∈ ({p, q, r, s} : Finset ℕ), ∀ y ∈ ({p, q, r, s} : Finset ℕ),
      c ∣ x + 1 → c ∣ y + 1 → x = y)
    (hAbundance : (∏ x ∈ coreWith2179742219647188991 b, W x) * W p * W q * W r * W s < 2) :
    fifthCoreFloor b ≤ s := by
  by_contra! hsLo
  obtain ⟨hIndependent, _, _⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  have hpLo := (hpq.trans (hqr.trans hrs)).trans hsLo
  have hqLo := (hqr.trans hrs).trans hsLo
  have hrLo := hrs.trans hsLo
  have checked : ∀ b ∈ partners,
      ∀ p ∈ (farCandidates b).filter (· < fifthCoreFloor b),
      ∀ q ∈ (secondCandidates b).filter (· < fifthCoreFloor b),
      ∀ r ∈ (secondCandidates b).filter (· < fifthCoreFloor b),
      ∀ s ∈ (shortFourthCandidates b).filter (· < fifthCoreFloor b),
        p < q → q < r → r < s → disjointSuccessors b p q r s →
        2 ≤ coreWeight b * W p * W q * W r * W s := by
    decide +kernel
  have hClosed := checked b hb p (Finset.mem_filter.mpr ⟨hpFar, hpLo⟩)
    q (Finset.mem_filter.mpr ⟨hqList, hqLo⟩) r (Finset.mem_filter.mpr ⟨hrList, hrLo⟩)
    s (Finset.mem_filter.mpr ⟨hsList, hsLo⟩) hpq hqr hrs hUnique
  rw [core_weight_eq hb] at hClosed
  exact not_lt_of_ge hClosed hAbundance

/-- The union of the fifth-prime lists from the two successor cases. -/
def fifthCandidates (b : ℕ) : Finset ℕ :=
  fifthCoreCandidates b ∪ (fifthSourcePairs b).image Prod.snd

theorem fifth_candidate_counts :
    (fifthCandidates 57541523965341613).card = 107 ∧
      (fifthCandidates 57541523968855453).card = 99 := by
  decide +kernel

theorem fifth_candidate_primality {b t : ℕ} (hb : b ∈ partners) (ht : t ∈ fifthCandidates b) :
    t.Prime := by
  rcases Finset.mem_union.mp ht with htCore | htSource
  · have checked : ∀ b ∈ partners, fifthCoreCandidates b ⊆ fifthCorePrimes := by decide +kernel
    exact prime_of_mem_fifthCorePrimes (checked b hb htCore)
  · obtain ⟨⟨v, x⟩, hv, rfl⟩ := Finset.mem_image.mp htSource
    exact fifth_source_pair_primality hb hv

/-- The fifth exterior prime is in the checked finite list, with a separate
certificate when its successor supplies an earlier exterior prime. -/
theorem far_fifth_candidate_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p C))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ fifthCoreFloor b ≤ s ∧ t < 1200000000000000000000000 ∧
      (∀ x ∈ P \ C, p ≤ x) ∧ (∀ x ∈ P \ insert p C, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p C), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p C)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p C))), t ≤ x) ∧
      (∀ x ∈ ({p, q, r, s} : Finset ℕ),
        ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ x + 1 → v ∈ C) ∧
      t ∈ fifthCandidates b ∧
      (∀ v ∈ ({p, q, r, s} : Finset ℕ), v ∣ t + 1 → (v, t) ∈ fifthSourcePairs b) ∧
      ((∀ v ∈ ({p, q, r, s} : Finset ℕ), ¬ v ∣ t + 1) → t ∈ fifthCoreCandidates b) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hPair, hrList, hsList, hpq, hqr, hrs, hst, htHi,
    hFirst, hSecond, hThird, hFourth, hFifth, hSupport, hSupplying, _, hCoreSupport⟩ :=
    far_fifth_supplying_cases h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨htP, htOut⟩ := Finset.mem_sdiff.mp ht
  let U := ({p, q, r, s} : Finset ℕ)
  have hUP : U ⊆ P := by
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hpP
    · exact hqP
    · exact hrP
    · exact hsP
  obtain ⟨hFree, hNoEleven, _⟩ := free_data b hb
  have hUnique := (facts hP (supported_eleven (e := n.factorization 11)) E).2.2.1
  have hDisjoint (c : ℕ) (hc : c ∈ free b) :
      ∀ x ∈ U, ∀ y ∈ U, c ∣ x + 1 → c ∣ y + 1 → x = y := by
    obtain ⟨hcPrime, hc2⟩ := hP c (hCoreP (hFree hc))
    have hc11 : c ≠ 11 := fun eq => hNoEleven (eq ▸ hc)
    intro x hx y hy hxDiv hyDiv
    exact hUnique c hcPrime hc2 (by simpa using hc11) x (hUP hx) y (hUP hy) hxDiv hyDiv
  have hAugP : insert s (insert r (insert q (insert p C))) ⊆ P :=
    Finset.insert_subset hsP (Finset.insert_subset hrP (Finset.insert_subset hqP (Finset.insert_subset hpP hCoreP)))
  have hAugProduct : (∏ x ∈ insert s (insert r (insert q (insert p C))), W x) =
      (∏ x ∈ C, W x) * W p * W q * W r * W s := by
    rw [Finset.prod_insert hsOut, Finset.prod_insert hrOut, Finset.prod_insert hqOut, Finset.prod_insert hpOut]
    ring
  have hAbundance := core_prod_lt_two hP E hAugP
  rw [hAugProduct] at hAbundance
  have hsFloor := fourth_floor_of_prefix hb hPair hrList hsList hpq hqr hrs hDisjoint hAbundance
  have hCoreList (hNoSource : ∀ v ∈ U, ¬ v ∣ t + 1) : t ∈ fifthCoreCandidates b := by
    have htOutC : t ∉ C := fun htC => htOut (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem htC))))
    obtain ⟨a, j, d, ha, hd, hEq⟩ :=
      shape_in_fifth_multipliers hP E hm4 he4 hb hCoreP htP htOutC (hCoreSupport hNoSource) htHi
    exact fifth_core_candidate_cases hb (hP t htP).1 ha hd hEq (hsFloor.trans_lt hst) htHi
  have htList : t ∈ fifthCandidates b := by
    by_cases hSupply : ∃ v ∈ U, v ∣ t + 1
    · obtain ⟨v, hv, hvDiv⟩ := hSupply
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(v, t), hSupplying v hv hvDiv, rfl⟩)
    · exact Finset.mem_union_left _ (hCoreList fun v hv hvDiv => hSupply ⟨v, hv, hvDiv⟩)
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hPair, hrList, hsList, hpq, hqr, hrs, hst, hsFloor, htHi,
    hFirst, hSecond, hThird, hFourth, hFifth, hSupport, htList, hSupplying, hCoreList⟩

end OMA.Erdos1052Z11FifthExteriorCandidateCases
