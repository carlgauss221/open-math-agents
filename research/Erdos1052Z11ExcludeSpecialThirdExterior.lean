import Erdos1052Z11ThirdExteriorAfterCore45
import Erdos1052Z11SpecialThirdCompanions
import Erdos1052Z11SpecialThirdRootExclusions
import Erdos1052Z11SpecialThirdWeightedCaps
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeSpecialThirdExterior

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarCandidatePrimes (prime_of_mem_farSurvivorPrimes)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates second_candidate_cases)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ThirdExteriorAfterCore45 (thirdBand far_third_prime_cases)
open OMA.Erdos1052Z11SupplyingPairCaps (extendedCore)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg seedRatio_le abundance_eq_of_balance)
open OMA.Erdos1052Z11WeightedExteriorRoots (exterior_prod_le_weighted)
open OMA.Erdos1052Z11FinitePureTailAtLargeFloor (pureTailBound pure_prod_le)
open OMA.Erdos1052Z11SpecialThirdCompanions (specialCompanions companion_of_pair companion_bounds)
open OMA.Erdos1052Z11SpecialThirdRootExclusions (root_factors_in_original_core)
open OMA.Erdos1052Z11SpecialThirdWeightedCaps
  (availableWithSpecial rootCandidatesWithSpecial rootFloorWithSpecial
    floor_bounds_with_special root_floor_cover_with_special weighted_cap_with_special)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private W B weight_one from Erdos1052Z11Without240283
open private free free_data from Erdos1052Z11Core45FarSieveData
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private five_dvd_seed from Erdos1052Z11SieveAfter10307263
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 19000
set_option maxHeartbeats 7000000

/-- With the supplying third prime and either companion present, the remaining
exterior abundance is too small if all remaining primes are larger. -/
theorem special_third_contradiction_of_balance {m e b t : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (ht : t ∈ specialCompanions b) (hU : insert t (extendedCore b) ⊆ P)
    (hFloor : ∀ x ∈ P \ insert t (extendedCore b), 1149339649797187947662 ≤ x) : False := by
  let C := coreWith2179742219647188991 b
  let U := insert t (extendedCore b)
  obtain ⟨htFar, htNe, htHi⟩ := companion_bounds hb ht
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  have htU : t ∈ U := Finset.mem_insert_self _ _
  have hAU : 574669824898593973831 ∈ U :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hRU : 1149339649797187947661 ∈ U :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hCU : C ⊆ U := fun _ hr =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
  have htNe11 : t ≠ 11 := by
    have hCheck : ∀ b ∈ partners, 11 ∉ farCandidates b := by decide +kernel
    exact fun eq => hCheck b hb (eq ▸ htFar)
  have hAvail (r : ℕ) (hr : r ∈ availableWithSpecial b t) : r.Prime ∧ r ≠ 2 ∧ r ≠ 11 := by
    rcases Finset.mem_insert.mp hr with hEq | hr
    · rw [hEq]
      exact ⟨(hP _ (hU hRU)).1, by decide, by decide⟩
    rcases Finset.mem_insert.mp hr with hEq | hr
    · rw [hEq]
      exact ⟨(hP _ (hU htU)).1, (hP _ (hU htU)).2, htNe11⟩
    have hrFree := (Finset.mem_filter.mp hr).1
    obtain ⟨hrPrime, hr2⟩ := hP _ (hCore (hFree hrFree))
    exact ⟨hrPrime, hr2, fun eq => hNoEleven (eq ▸ hrFree)⟩
  obtain ⟨_, _, hUnique, hFive, _, _, _, hSixtyOne⟩ := facts hP (supported_eleven (e := e)) E
  have hRoot (x : ℕ) (hx : x ∈ P \ U)
      (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 → r ∈ U)
      (hSome : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ x + 1) :
      ∃ r ∈ availableWithSpecial b t,
        r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ x + 1 ∧ rootFloorWithSpecial b t r ≤ x := by
    obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
    have hNoShare {r : ℕ} (hrPrime : r.Prime) (hr2 : r ≠ 2) (hr11 : r ≠ 11)
        (hrD : r ∣ x + 1) {y : ℕ} (hy : y ∈ U) : ¬ r ∣ y + 1 := by
      intro hyD
      exact hxOut ((hUnique r hrPrime hr2 (by simpa using hr11) x hxP y (hU hy) hrD hyD) ▸ hy)
    obtain ⟨r, hrPrime, hr2, hr11, hrD⟩ := hSome
    have hrAvail : r ∈ availableWithSpecial b t := by
      have hrC := hFactors r hrPrime hr2 hr11 hrD
      simp only [U, extendedCore, Finset.mem_insert] at hrC
      rcases hrC with rfl | rfl | rfl | hrC
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_self _ _
      · exact (hNoShare hrPrime hr2 hr11 hrD hRU (by decide)).elim
      · have hrFree : r ∈ free b := by
          rcases hCover r hrC with rfl | rfl | hrFree | ⟨y, hy, hyD⟩
          · exact (hFive 5 (by decide) (by decide) (by decide) (five_dvd_seed hm4) x hxP hrD).elim
          · exact (hSixtyOne 61 (by decide) (by decide) (by decide)
              (sixty_one_dvd_eleven_pow_add_one he4) x hxP hrD).elim
          · exact hrFree
          · exact (hNoShare hrPrime hr2 hr11 hrD (hCU hy) hyD).elim
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨hrFree, hNoShare hrPrime hr2 hr11 hrD htU, hNoShare hrPrime hr2 hr11 hrD hAU⟩))
    by_cases hxHi : x < 6700000000000000000000
    · have hFactorsC := root_factors_in_original_core hP E hm4 he4 hb hCore hU
        htFar htNe htHi hx hFactors (hFloor x hx) hxHi
      obtain ⟨a, j, d, ha, hd, hEq⟩ :=
        Erdos1052Z11SecondCoreMultiplier.shape_in_multipliers hP E hm4 he4 hb hCore
          hxP (fun h => hxOut (hCU h)) hFactorsC hxHi
      have hxLo := hFloor x hx
      have hxList := second_candidate_cases hb (hP x hxP).1 ha hd hEq
        ((by decide : 58922351164924629224 ≤ 1149339649797187947662).trans hxLo) hxHi
      have hxWeighted : x ∈ rootCandidatesWithSpecial b t := by
        refine Finset.mem_filter.mpr ⟨hxList, ?_⟩
        intro c hc hBoth
        obtain ⟨hcPrime, hc2⟩ := hP c (hCore (hFree hc))
        have hc11 : c ≠ 11 := fun eq => hNoEleven (eq ▸ hc)
        rcases hBoth.1 with hT | hA
        · exact hNoShare hcPrime hc2 hc11 hBoth.2 htU hT
        · exact hNoShare hcPrime hc2 hc11 hBoth.2 hAU hA
      obtain ⟨c, hc, hcD, hcFloor⟩ := root_floor_cover_with_special hb ht hxWeighted hxLo ⟨r, hrAvail, hrD⟩
      obtain ⟨hcPrime, hc2, hc11⟩ := hAvail c hc
      exact ⟨c, hc, hcPrime, hc2, hc11, hcD, hcFloor⟩
    · exact ⟨r, hrAvail, hrPrime, hr2, hr11, hrD,
        (floor_bounds_with_special hb ht r hrAvail).2.trans (Nat.le_of_not_gt hxHi)⟩
  have hOutside := exterior_prod_le_weighted hP E (by decide : 3 ≤ 1149339649797187947662)
    hFloor (fun r hr => (floor_bounds_with_special hb ht r hr).1) hRoot (pure_prod_le le_rfl)
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCore
  have hE := abundance_eq_of_balance hP E
  rw [← Finset.prod_sdiff (f := W) hU] at hE
  have hUpper : (2 : ℚ) ≤ seedRatio 382 78 * (∏ r ∈ U, W r) *
      ((∏ r ∈ availableWithSpecial b t, B (rootFloorWithSpecial b t r)) *
        pureTailBound 1149339649797187947662) := by
    rw [← hE]
    have hCorePos : 0 ≤ ∏ r ∈ U, W r :=
      Finset.prod_nonneg fun r _ => zero_le_one.trans (weight_one r)
    have hOutsidePos : 0 ≤ ∏ r ∈ P \ U, W r :=
      Finset.prod_nonneg fun r _ => zero_le_one.trans (weight_one r)
    rw [mul_comm (∏ r ∈ P \ U, W r), ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) hCorePos) hOutside
      hOutsidePos (mul_nonneg (seedRatio_nonneg _ _) hCorePos)
  exact (not_lt_of_ge hUpper) (weighted_cap_with_special hb ht)

/-- The first two exterior primes contribute no odd factor to the third successor. -/
theorem far_third_cases_without_special {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧
      p < q ∧ q < r ∧ r < s ∧ r < (thirdBand q).2 ∧ r < 4000000000000000000000 ∧
      (∀ v ∈ P \ C, p ≤ v) ∧ (∀ v ∈ P \ insert p C, q ≤ v) ∧
      (∀ v ∈ P \ insert q (insert p C), r ≤ v) ∧
      (∀ v ∈ P \ insert r (insert q (insert p C)), s ≤ v) ∧
      (∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ r + 1 → v ∈ C) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun v => ¬ v ∈ ({11} : Finset ℕ))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, hPair, hrList, hpq, hqr, hrs, hrHi, hrUpper,
    hFirst, hSecond, hThird, hFourth, hFactors, hSupplying⟩ :=
    far_third_prime_cases h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hrNe : r ≠ 1149339649797187947661 := by
    intro hEq
    have hA : 574669824898593973831 ∈ insert q (insert p C) := by
      apply hFactors _ (prime_of_mem_farSurvivorPrimes (by decide +kernel)) (by decide) (by decide)
      rw [hEq]
      decide
    have hNoA : ∀ b ∈ partners, 574669824898593973831 ∉ coreWith2179742219647188991 b := by
      decide +kernel
    have hPos : p = 574669824898593973831 ∨ q = 574669824898593973831 := by
      rcases Finset.mem_insert.mp hA with hqEq | ha1
      · exact Or.inr hqEq.symm
      rcases Finset.mem_insert.mp ha1 with hpEq | hCoreMem
      · exact Or.inl hpEq.symm
      · exact (hNoA b hb hCoreMem).elim
    obtain ⟨t, ht, hRoles⟩ := companion_of_pair hPair hPos
    have hAug : insert t (extendedCore b) = insert r (insert q (insert p C)) := by
      rcases hRoles with ⟨hpEq, hqEq⟩ | ⟨hpEq, hqEq⟩
      · rw [hpEq, hqEq, hEq]
        exact Finset.insert_comm _ _ _
      · rw [hpEq, hqEq, hEq]
        change insert t (insert 1149339649797187947661 (insert 574669824898593973831 C)) =
          insert 1149339649797187947661 (insert 574669824898593973831 (insert t C))
        rw [Finset.insert_comm t 1149339649797187947661,
          Finset.insert_comm t 574669824898593973831]
    have hExt : insert t (extendedCore b) ⊆ P := by
      rw [hAug]
      exact Finset.insert_subset (Finset.mem_sdiff.mp hr).1
        (Finset.insert_subset (Finset.mem_sdiff.mp hq).1
          (Finset.insert_subset (Finset.mem_sdiff.mp hp).1 hCoreP))
    have hFloor : ∀ v ∈ P \ insert t (extendedCore b), 1149339649797187947662 ≤ v := by
      rw [hAug]
      intro v hv
      obtain ⟨hvP, hvOut⟩ := Finset.mem_sdiff.mp hv
      have hvEarlier : v ∈ P \ insert q (insert p C) :=
        Finset.mem_sdiff.mpr ⟨hvP, fun hu => hvOut (Finset.mem_insert_of_mem hu)⟩
      have hlt := lt_of_le_of_ne (hThird v hvEarlier)
        (fun eq => hvOut (Finset.mem_insert.mpr (Or.inl eq.symm)))
      rw [hEq] at hlt
      exact Nat.succ_le_of_lt hlt
    exact special_third_contradiction_of_balance hP E hm4 he4 hb hCoreP ht hExt hFloor
  have hList : r ∈ secondCandidates b := (Finset.mem_insert.mp hrList).resolve_left hrNe
  refine ⟨p, hp, q, hq, r, hr, s, hs, hPair, hList, hpq, hqr, hrs, hrHi, hrUpper,
    hFirst, hSecond, hThird, hFourth, ?_⟩
  intro v hvPrime hv2 hv11 hvD
  rcases Finset.mem_insert.mp (hFactors v hvPrime hv2 hv11 hvD) with rfl | hEarlier
  · exact (hrNe (hSupplying (Or.inr hvD)).1).elim
  rcases Finset.mem_insert.mp hEarlier with rfl | hC
  · exact (hrNe (hSupplying (Or.inl hvD)).1).elim
  · exact hC

end OMA.Erdos1052Z11ExcludeSpecialThirdExterior
