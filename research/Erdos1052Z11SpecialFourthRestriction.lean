import Erdos1052Z11FourthExteriorAfterCore45
import Erdos1052Z11SpecialFourthPrefixes
import Erdos1052Z11SpecialFourthRoots
import Erdos1052Z11SpecialFourthWeightedCaps
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SpecialFourthRestriction

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11FourthExteriorAfterCore45 (far_fourth_prime_cases)
open OMA.Erdos1052Z11SpecialFourthPrefixes
  (specialFourthPrefixes special_fourth_prefix_of_balance prefix_data)
open OMA.Erdos1052Z11SpecialFourthRoots (root_factors_in_original_core)
open OMA.Erdos1052Z11SpecialFourthWeightedCaps
  (availableAfterSpecialFourth rootCandidatesAfterSpecialFourth rootFloorAfterSpecialFourth
    floor_bounds_after_special_fourth root_floor_cover_after_special_fourth remainingPairs weighted_cap_cases)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg seedRatio_le abundance_eq_of_balance)
open OMA.Erdos1052Z11WeightedExteriorRoots (exterior_prod_le_weighted)
open OMA.Erdos1052Z11FinitePureTailAtLargeFloor (pureTailBound pure_prod_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private W B weight_one from Erdos1052Z11Without240283
open private free free_data from Erdos1052Z11Core45FarSieveData
open private far_floor from Erdos1052Z11SuppliesFirstShape
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private five_dvd_seed from Erdos1052Z11SieveAfter10307263
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 19000
set_option maxHeartbeats 8000000

/-- Product bound after the four insertions, with a separate bound for the pure paths. -/
def specialFourthAbundanceCap (b p q r : ℕ) (pureBound : ℚ) : ℚ :=
  seedRatio 382 78 * (∏ x ∈ insert 1149339649797187947661
    (insert r (insert q (insert p (coreWith2179742219647188991 b)))), W x) *
    ((∏ v ∈ availableAfterSpecialFourth b p q r, B (rootFloorAfterSpecialFourth b p q r v)) *
      pureBound)

/-- Bound the abundance beyond a prefix containing the supplying fourth prime. -/
theorem special_fourth_abundance_le {m e b p q r : ℕ} {P : Finset ℕ} {pureBound : ℚ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (hR : 1149339649797187947661 ∈ P)
    (hPrefix : (p, q, r) ∈ specialFourthPrefixes b)
    (hpq : p < q) (hqr : q < r) (hrR : r < 1149339649797187947661)
    (hFloor : ∀ x ∈ P \ insert 1149339649797187947661
        (coreWith2179742219647188991 b ∪ ({p, q, r} : Finset ℕ)),
        1149339649797187947661 < x)
    (hPure : ∀ T : Finset ℕ, (∀ x ∈ T, x.Prime ∧ 1149339649797187947662 ≤ x) →
      (∀ x ∈ T, ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) → (∏ x ∈ T, B x) ≤ pureBound) :
    2 ≤ specialFourthAbundanceCap b p q r pureBound := by
  let C := coreWith2179742219647188991 b
  let U := ({p, q, r} : Finset ℕ)
  let C' := insert 1149339649797187947661 (C ∪ U)
  let available := availableAfterSpecialFourth b p q r
  let floor := rootFloorAfterSpecialFourth b p q r
  have hpU : p ∈ U := by simp [U]
  have hqU : q ∈ U := by simp [U]
  have hrU : r ∈ U := by simp [U]
  have hUP : U ⊆ P := by
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hp
    · exact hq
    · exact hr
  have hC'P : C' ⊆ P := Finset.insert_subset hR (Finset.union_subset hCore hUP)
  obtain ⟨hpFar, hqFar, hrFar⟩ := prefix_data hb hPrefix
  have hUFar : U ⊆ farCandidates b := by
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hpFar
    · exact hqFar
    · exact hrFar
  have hBelow (x : ℕ) (hx : x ∈ U) : x < 1149339649797187947661 := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hpq.trans (hqr.trans hrR)
    · exact hqr.trans hrR
    · exact hrR
  have hR' : 1149339649797187947661 ∈ C' := Finset.mem_insert_self _ _
  have hUC' : U ⊆ C' := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_right C hx)
  have hCC' : C ⊆ C' := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left U hx)
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  obtain ⟨_, _, hUnique, hFive, _, _, _, hSixtyOne⟩ := facts hP (supported_eleven (e := e)) E
  have hAvailablePrime (v : ℕ) (hv : v ∈ available) : v.Prime ∧ v ≠ 2 ∧ v ≠ 11 := by
    change v ∈ availableAfterSpecialFourth b p q r at hv
    rw [availableAfterSpecialFourth] at hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨(hP _ hR).1, by decide, by decide⟩
    rcases Finset.mem_union.mp hv with hv | hv
    · have hvU : v ∈ U := (Finset.mem_erase.mp hv).2
      obtain ⟨hvPrime, hv2⟩ := hP v (hUP hvU)
      have hvFloor := far_floor b hb v (hUFar hvU)
      exact ⟨hvPrime, hv2, by omega⟩
    · have hvFree := (Finset.mem_filter.mp hv).1
      obtain ⟨hvPrime, hv2⟩ := hP v (hCore (hFree hvFree))
      exact ⟨hvPrime, hv2, fun eq => hNoEleven (eq ▸ hvFree)⟩
  have hRoot (x : ℕ) (hx : x ∈ P \ C')
      (hFactors : ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ x + 1 → v ∈ C')
      (hSome : ∃ v : ℕ, v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ x + 1) :
      ∃ v ∈ available, v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ x + 1 ∧ floor v ≤ x := by
    obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
    have hxLo := hFloor x hx
    have hNoShare {v y : ℕ} (hvPrime : v.Prime) (hv2 : v ≠ 2) (hv11 : v ≠ 11)
        (hvDiv : v ∣ x + 1) (hy : y ∈ C') : ¬ v ∣ y + 1 := by
      intro hyDiv
      exact hxOut ((hUnique v hvPrime hv2 (by simpa using hv11) x hxP y (hC'P hy) hvDiv hyDiv) ▸ hy)
    obtain ⟨v, hvPrime, hv2, hv11, hvDiv⟩ := hSome
    have hvAvailable : v ∈ available := by
      change v ∈ availableAfterSpecialFourth b p q r
      rw [availableAfterSpecialFourth]
      rcases Finset.mem_insert.mp (hFactors v hvPrime hv2 hv11 hvDiv) with rfl | hvCU
      · exact Finset.mem_insert_self _ _
      rcases Finset.mem_union.mp hvCU with hvC | hvU
      · have hvFree : v ∈ free b := by
          rcases hCover v hvC with rfl | rfl | hv | ⟨y, hy, hyDiv⟩
          · exact (hFive 5 (by decide) (by decide) (by decide) (five_dvd_seed hm4) x hxP hvDiv).elim
          · exact (hSixtyOne 61 (by decide) (by decide) (by decide)
              (sixty_one_dvd_eleven_pow_add_one he4) x hxP hvDiv).elim
          · exact hv
          · exact (hNoShare hvPrime hv2 hv11 hvDiv (hCC' hy) hyDiv).elim
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hvFree, hNoShare hvPrime hv2 hv11 hvDiv (hUC' hpU),
            hNoShare hvPrime hv2 hv11 hvDiv (hUC' hqU),
            hNoShare hvPrime hv2 hv11 hvDiv (hUC' hrU)⟩))
      · have hvNe : v ≠ 574669824898593973831 := by
          intro hEq
          exact hNoShare hvPrime hv2 hv11 hvDiv hR' (hEq ▸ (by decide :
            574669824898593973831 ∣ 1149339649797187947661 + 1))
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvNe, hvU⟩))
    by_cases hxHi : x < 6700000000000000000000
    · obtain ⟨_, hxList⟩ := root_factors_in_original_core hP E hm4 he4 hb hCore hUP hUFar hx
        (fun u hu => (hBelow u hu).trans hxLo) hFactors hxLo hxHi
      have hxRoot : x ∈ rootCandidatesAfterSpecialFourth b p q r := by
        unfold rootCandidatesAfterSpecialFourth
        refine Finset.mem_filter.mpr ⟨hxList, hxLo, ?_⟩
        intro c hc hBoth
        obtain ⟨hcPrime, hc2⟩ := hP c (hCore (hFree hc))
        have hc11 : c ≠ 11 := fun eq => hNoEleven (eq ▸ hc)
        rcases hBoth.1 with hpD | hqD | hrD
        · exact hNoShare hcPrime hc2 hc11 hBoth.2 (hUC' hpU) hpD
        · exact hNoShare hcPrime hc2 hc11 hBoth.2 (hUC' hqU) hqD
        · exact hNoShare hcPrime hc2 hc11 hBoth.2 (hUC' hrU) hrD
      obtain ⟨c, hc, hcDiv, hcFloor⟩ :=
        root_floor_cover_after_special_fourth hxRoot hxLo ⟨v, hvAvailable, hvDiv⟩
      obtain ⟨hcPrime, hc2, hc11⟩ := hAvailablePrime c hc
      exact ⟨c, hc, hcPrime, hc2, hc11, hcDiv, hcFloor⟩
    · exact ⟨v, hvAvailable, hvPrime, hv2, hv11, hvDiv,
        (floor_bounds_after_special_fourth b p q r v).2.trans (Nat.le_of_not_gt hxHi)⟩
  have hOutside := exterior_prod_le_weighted hP E (by decide : 3 ≤ 1149339649797187947662)
    (fun x hx => Nat.succ_le_of_lt (hFloor x hx))
    (fun v _ => (floor_bounds_after_special_fourth b p q r v).1) hRoot hPure
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCore
  have hE := abundance_eq_of_balance hP E
  rw [← Finset.prod_sdiff (f := W) hC'P] at hE
  have hUpper : (2 : ℚ) ≤ seedRatio 382 78 * (∏ x ∈ C', W x) *
      ((∏ v ∈ available, B (floor v)) * pureBound) := by
    rw [← hE]
    have hCorePos : 0 ≤ ∏ x ∈ C', W x := Finset.prod_nonneg fun x _ => zero_le_one.trans (weight_one x)
    have hOutsidePos : 0 ≤ ∏ x ∈ P \ C', W x := Finset.prod_nonneg fun x _ => zero_le_one.trans (weight_one x)
    rw [mul_comm (∏ x ∈ P \ C', W x), ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) hCorePos) hOutside
      hOutsidePos (mul_nonneg (seedRatio_nonneg _ _) hCorePos)
  have hAug : C' = insert 1149339649797187947661 (insert r (insert q (insert p C))) := by
    ext x
    simp only [C', U, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    tauto
  rw [hAug] at hUpper
  exact hUpper

theorem remaining_pair_counts :
    (remainingPairs 57541523965341613).card = 12 ∧
      (remainingPairs 57541523968855453).card = 8 := by
  decide +kernel

theorem remaining_pair_bounds {b p q : ℕ} (hb : b ∈ partners) (hPair : (p, q) ∈ remainingPairs b) :
    p ≤ 70243201813508792023 ∧
      q ≤ if b = 57541523965341613 then 177917354031751407391 else 117845041088275939327 := by
  have checked : ∀ b ∈ partners, ∀ pq ∈ remainingPairs b,
      pq.1 ≤ 70243201813508792023 ∧
        pq.2 ≤ if b = 57541523965341613 then 177917354031751407391 else 117845041088275939327 := by
    decide +kernel
  exact checked b hb (p, q) hPair

/-- The weighted bound applies on `n` when the special supplying prime is fourth. -/
theorem far_fourth_special_abundance {n b : ℕ} {pureBound : ℚ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hPure : ∀ T : Finset ℕ, (∀ x ∈ T, x.Prime ∧ 1149339649797187947662 ≤ x) →
      (∀ x ∈ T, ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) → (∏ x ∈ T, B x) ≤ pureBound) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)),
      p < q ∧ q < r ∧ r < s ∧
      (∀ t ∈ P \ C, p ≤ t) ∧ (∀ t ∈ P \ insert p C, q ≤ t) ∧
      (∀ t ∈ P \ insert q (insert p C), r ≤ t) ∧
      (∀ t ∈ P \ insert r (insert q (insert p C)), s ≤ t) ∧
      (s = 1149339649797187947661 →
        (p, q, r) ∈ specialFourthPrefixes b ∧ 2 ≤ specialFourthAbundanceCap b p q r pureBound) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, hPair, hrList, hpq, hqr, hrs, _, _,
    hFirst, hSecond, hThird, hFourth, _, hFactors, _, _⟩ :=
    far_fourth_prime_cases h hS hm4 he4 hb hCore hAbsent
  refine ⟨p, hp, q, hq, r, hr, s, hs, hpq, hqr, hrs, hFirst, hSecond, hThird, hFourth, ?_⟩
  rintro rfl
  let U := ({p, q, r} : Finset ℕ)
  have hUnion : C ∪ U = insert r (insert q (insert p C)) := by
    ext t
    simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hAPrime : Nat.Prime 574669824898593973831 :=
    Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  have hNotCore : ∀ b ∈ partners, 574669824898593973831 ∉ coreWith2179742219647188991 b := by
    decide +kernel
  have hA := hFactors _ hAPrime (by decide) (by decide) (by decide)
  rw [← hUnion] at hA
  have hAU : 574669824898593973831 ∈ U := (Finset.mem_union.mp hA).resolve_left (hNotCore b hb)
  have hCases : p = 574669824898593973831 ∨ q = 574669824898593973831 ∨ r = 574669824898593973831 := by
    simpa [U, eq_comm] using hAU
  have hpP := (Finset.mem_sdiff.mp hp).1
  have hqP := (Finset.mem_sdiff.mp hq).1
  have hrP := (Finset.mem_sdiff.mp hr).1
  have hsP := (Finset.mem_sdiff.mp hs).1
  have hPrefix := special_fourth_prefix_of_balance hP E hb hCoreP hpP hqP hrP hPair hrList hqr hrs hCases
  refine ⟨hPrefix, special_fourth_abundance_le hP E hm4 he4 hb hCoreP hpP hqP hrP hsP hPrefix
    hpq hqr hrs ?_ hPure⟩
  rw [hUnion]
  intro x hx
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  have hxEarlier : x ∈ P \ insert r (insert q (insert p C)) :=
    Finset.mem_sdiff.mpr ⟨hxP, fun h => hxOut (Finset.mem_insert_of_mem h)⟩
  exact lt_of_le_of_ne (hFourth x hxEarlier)
    (fun hEq => hxOut (Finset.mem_insert.mpr (Or.inl hEq.symm)))

/-- If the special supplying prime is fourth, the prime it supplies is third. -/
theorem far_fourth_with_source_restriction {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)),
      p < q ∧ q < r ∧ r < s ∧
      (∀ t ∈ P \ C, p ≤ t) ∧ (∀ t ∈ P \ insert p C, q ≤ t) ∧
      (∀ t ∈ P \ insert q (insert p C), r ≤ t) ∧
      (∀ t ∈ P \ insert r (insert q (insert p C)), s ≤ t) ∧
      (s = 1149339649797187947661 →
        r = 574669824898593973831 ∧ (p, q) ∈ remainingPairs b) := by
  obtain ⟨p, hp, q, hq, r, hr, s, hs, hpq, hqr, hrs, hFirst, hSecond, hThird, hFourth, hSpecial⟩ :=
    far_fourth_special_abundance h hS hm4 he4 hb hCore hAbsent (pure_prod_le le_rfl)
  refine ⟨p, hp, q, hq, r, hr, s, hs, hpq, hqr, hrs, hFirst, hSecond, hThird, hFourth, ?_⟩
  intro hsEq
  obtain ⟨hPrefix, hBound⟩ := hSpecial hsEq
  exact (weighted_cap_cases hb hPrefix).resolve_left (not_lt_of_ge hBound)

end OMA.Erdos1052Z11SpecialFourthRestriction
