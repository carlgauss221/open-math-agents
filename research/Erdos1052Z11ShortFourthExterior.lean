import Erdos1052Z11ExcludeSpecialFourthExterior
import Erdos1052Z11FourthRootWindow
import Erdos1052Z11ShortFourthCaps
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ShortFourthExterior

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ThirdExteriorCandidates (thirdCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11FarExteriorPairsAfterCore45 (independentPairs)
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11FourthExteriorCaps (third_data)
open OMA.Erdos1052Z11FourthHighCoreSieve (highCoreCandidates)
open OMA.Erdos1052Z11FourthExteriorCandidateCases (fourthCandidates)
open OMA.Erdos1052Z11ExcludeSpecialFourthExterior (far_fourth_cases_without_special)
open OMA.Erdos1052Z11FourthRootWindow (root_mem_window_candidates)
open OMA.Erdos1052Z11ShortFourthCaps
  (availableAfterShortFourth rootCandidatesAfterShortFourth rootFloorAfterShortFourth floor_bounds_after_short_fourth
    root_floor_cover_after_short_fourth weighted_short_fourth_cap coarse_cap_high_second coarse_cap_high_third)
open OMA.Erdos1052Z11ExteriorCore45Certificates (available_count seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg seedRatio_le abundance_eq_of_balance)
open OMA.Erdos1052Z11ExteriorCapAfterThreeInserts (least_exterior_after_three_insert_lt_of_pure_cap)
open OMA.Erdos1052Z11WeightedExteriorRoots (exterior_prod_le_weighted)
open OMA.Erdos1052Z11PrimePureTail (primePureTailBound prime_pure_prod_le)
open OMA.Erdos1052Z11ExtendedPrimePureTail (extendedPureTailBound extended_pure_prod_le)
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

/-- Fourth candidates below the uniform cutoff and above the third-prime floor. -/
def shortFourthCandidates (b : ℕ) : Finset ℕ :=
  (secondCandidates b).filter (fun s => 70243201813508792023 < s ∧ s < 4700000000000000000000)

theorem short_fourth_counts :
    (shortFourthCandidates 57541523965341613).card = 34 ∧
      (shortFourthCandidates 57541523968855453).card = 31 := by
  decide +kernel

/-- All fourth exterior primes are below the low-window cutoff in the two far profiles. -/
theorem far_fourth_short_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun t => ¬ t ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧
      p < q ∧ q < r ∧ r < s ∧ r < 4000000000000000000000 ∧ s < 4700000000000000000000 ∧
      (∀ t ∈ P \ C, p ≤ t) ∧ (∀ t ∈ P \ insert p C, q ≤ t) ∧
      (∀ t ∈ P \ insert q (insert p C), r ≤ t) ∧
      (∀ t ∈ P \ insert r (insert q (insert p C)), s ≤ t) ∧
      s ∈ shortFourthCandidates b ∧
      (∀ x ∈ ({p, q, r, s} : Finset ℕ),
        ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ x + 1 → t ∈ C) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun t => ¬ t ∈ ({11} : Finset ℕ))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, hPair, hrList, hpq, hqr, hrs, hrHi, _,
    hFirst, hSecond, hThird, hFourth, hsList, hSupport⟩ :=
    far_fourth_cases_without_special h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  have hpFloor := far_floor b hb p hpFar
  obtain ⟨hqFloor, hqFar⟩ := second_data hb hqList hqHi
  obtain ⟨hrFar, hrFloor⟩ := third_data hb hrList hrHi (hqFloor.trans_lt hqr)
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCoreP
  have hsCut : s < 4700000000000000000000 := by
    by_contra! hsLarge
    have hCard : (availableCoreFactors C).card + 3 ≤ 20 := by
      change (availableCoreFactors (coreWith2179742219647188991 b)).card + 3 ≤ 20
      rw [available_count b hb]
    have hCoarse {lq lr : ℕ} (hlq : 0 < lq) (hql : lq ≤ q) (hlr : 0 < lr) (hrl : lr ≤ r)
        (hCap : seedRatio 382 78 * (∏ x ∈ C, W x) * W 58922351164924629223 * W lq * W lr *
          (B 4700000000000000000000 ^ 20 * primePureTailBound 4700000000000000000000) < 2) :
        False := by
      obtain ⟨x, hx, hxHi, _, _⟩ :=
        least_exterior_after_three_insert_lt_of_pure_cap hP E hCoreP hpP hpOut hqP hqOut hrP hrOut
          (by decide) hpFloor hlq hql hlr hrl hCard hm he (by decide)
          (prime_pure_prod_le (by decide)) hCap
      exact not_lt_of_ge (hsLarge.trans (hFourth x hx)) hxHi
    have hqSmall : q < 100000000000000000000 := by
      by_contra! hqBig
      exact hCoarse (by decide) hqBig (by decide) (hqBig.trans hqr.le) (coarse_cap_high_second hb)
    have hrSmall : r < 200000000000000000000 := by
      by_contra! hrBig
      exact hCoarse (by decide) hqFloor (by decide) hrBig (coarse_cap_high_third hb)
    let U := ({p, q, r} : Finset ℕ)
    let C' := C ∪ U
    let available := availableAfterShortFourth b p q r
    let floor := rootFloorAfterShortFourth b p q r
    have hUnion : C' = insert r (insert q (insert p C)) := by
      ext t
      simp only [C', U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (ht | ht | ht | ht)
        · exact Or.inr (Or.inr (Or.inr ht))
        · exact Or.inr (Or.inr (Or.inl ht))
        · exact Or.inr (Or.inl ht)
        · exact Or.inl ht
      · rintro (ht | ht | ht | ht)
        · exact Or.inr (Or.inr (Or.inr ht))
        · exact Or.inr (Or.inr (Or.inl ht))
        · exact Or.inr (Or.inl ht)
        · exact Or.inl ht
    have hpU : p ∈ U := by simp [U]
    have hqU : q ∈ U := by simp [U]
    have hrU : r ∈ U := by simp [U]
    have hUP : U ⊆ P := by
      intro x hx
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hpP
      · exact hqP
      · exact hrP
    have hUFar : U ⊆ farCandidates b := by
      intro x hx
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hpFar
      · exact hqFar
      · exact hrFar
    have hUSmall (x : ℕ) (hx : x ∈ U) : x < 200000000000000000000 := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hpq.trans (hqr.trans hrSmall)
      · exact hqr.trans hrSmall
      · exact hrSmall
    have hC'P : C' ⊆ P := Finset.union_subset hCoreP hUP
    have hFloor (x : ℕ) (hx : x ∈ P \ C') : 4700000000000000000000 ≤ x := by
      rw [hUnion] at hx
      exact hsLarge.trans (hFourth x hx)
    obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
    obtain ⟨_, _, hUnique, hFive, _, _, _, hSixtyOne⟩ := facts hP (supported_eleven (e := n.factorization 11)) E
    have hFreePrime (v : ℕ) (hv : v ∈ free b) : v.Prime ∧ v ≠ 2 ∧ v ≠ 11 := by
      obtain ⟨hvPrime, hv2⟩ := hP v (hCoreP (hFree hv))
      exact ⟨hvPrime, hv2, fun eq => hNoEleven (eq ▸ hv)⟩
    have hDisjoint (c : ℕ) (hc : c ∈ free b) :
        ¬ (c ∣ p + 1 ∧ c ∣ q + 1) ∧ ¬ (c ∣ p + 1 ∧ c ∣ r + 1) ∧
          ¬ (c ∣ q + 1 ∧ c ∣ r + 1) := by
      obtain ⟨hcPrime, hc2, hc11⟩ := hFreePrime c hc
      have hSource := hUnique c hcPrime hc2 (by simpa using hc11)
      exact ⟨fun h => hpq.ne (hSource p hpP q hqP h.1 h.2),
        fun h => (hpq.trans hqr).ne (hSource p hpP r hrP h.1 h.2),
        fun h => hqr.ne (hSource q hqP r hrP h.1 h.2)⟩
    have hAvailablePrime (v : ℕ) (hv : v ∈ available) : v.Prime ∧ v ≠ 2 ∧ v ≠ 11 := by
      change v ∈ availableAfterShortFourth b p q r at hv
      rw [availableAfterShortFourth] at hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨hvPrime, hv2⟩ := hP v (hUP hv)
        have hvFloor := far_floor b hb v (hUFar hv)
        exact ⟨hvPrime, hv2, by omega⟩
      · exact hFreePrime v (Finset.mem_filter.mp hv).1
    have hRoot (x : ℕ) (hx : x ∈ P \ C')
        (hFactors : ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ x + 1 → v ∈ C')
        (hSome : ∃ v : ℕ, v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ x + 1) :
        ∃ v ∈ available, v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ x + 1 ∧ floor v ≤ x := by
      obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
      have hNoShare {v y : ℕ} (hvPrime : v.Prime) (hv2 : v ≠ 2) (hv11 : v ≠ 11)
          (hvDiv : v ∣ x + 1) (hy : y ∈ C') : ¬ v ∣ y + 1 := by
        intro hyDiv
        exact hxOut ((hUnique v hvPrime hv2 (by simpa using hv11) x hxP y (hC'P hy) hvDiv hyDiv) ▸ hy)
      have hFromU {u : ℕ} (hu : u ∈ U) : u ∈ C' := Finset.mem_union_right C hu
      obtain ⟨v, hvPrime, hv2, hv11, hvDiv⟩ := hSome
      have hvAvailable : v ∈ available := by
        change v ∈ availableAfterShortFourth b p q r
        rw [availableAfterShortFourth]
        rcases Finset.mem_union.mp (hFactors v hvPrime hv2 hv11 hvDiv) with hvC | hvU
        · have hvFree : v ∈ free b := by
            rcases hCover v hvC with rfl | rfl | hv | ⟨y, hy, hyDiv⟩
            · exact (hFive 5 (by decide) (by decide) (by decide) (five_dvd_seed hm4) x hxP hvDiv).elim
            · exact (hSixtyOne 61 (by decide) (by decide) (by decide)
                (sixty_one_dvd_eleven_pow_add_one he4) x hxP hvDiv).elim
            · exact hv
            · exact (hNoShare hvPrime hv2 hv11 hvDiv (Finset.mem_union_left U hy) hyDiv).elim
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvFree,
            hNoShare hvPrime hv2 hv11 hvDiv (hFromU hpU),
            hNoShare hvPrime hv2 hv11 hvDiv (hFromU hqU),
            hNoShare hvPrime hv2 hv11 hvDiv (hFromU hrU)⟩)
        · exact Finset.mem_union_left _ hvU
      by_cases hxHi : x < 200000000000000000000000
      · have hxList := root_mem_window_candidates hP E hm4 he4 hb hCoreP hUP hUFar hUSmall hxP hxOut
          hFactors (hFloor x hx) hxHi
        have hxRoot : x ∈ rootCandidatesAfterShortFourth b p q r := by
          unfold rootCandidatesAfterShortFourth
          refine Finset.mem_filter.mpr ⟨hxList, hFloor x hx, ?_⟩
          intro c hc hBoth
          obtain ⟨hcPrime, hc2, hc11⟩ := hFreePrime c hc
          rcases hBoth.1 with hpD | hqD | hrD
          · exact hNoShare hcPrime hc2 hc11 hBoth.2 (hFromU hpU) hpD
          · exact hNoShare hcPrime hc2 hc11 hBoth.2 (hFromU hqU) hqD
          · exact hNoShare hcPrime hc2 hc11 hBoth.2 (hFromU hrU) hrD
        obtain ⟨c, hc, hcDiv, hcFloor⟩ := root_floor_cover_after_short_fourth hxRoot ⟨v, hvAvailable, hvDiv⟩
        obtain ⟨hcPrime, hc2, hc11⟩ := hAvailablePrime c hc
        exact ⟨c, hc, hcPrime, hc2, hc11, hcDiv, hcFloor⟩
      · exact ⟨v, hvAvailable, hvPrime, hv2, hv11, hvDiv,
          (floor_bounds_after_short_fourth b p q r v).2.trans (Nat.le_of_not_gt hxHi)⟩
    have hOutside := exterior_prod_le_weighted hP E (by decide : 3 ≤ 4700000000000000000000)
      hFloor (fun v _ => (floor_bounds_after_short_fourth b p q r v).1) hRoot (extended_pure_prod_le (by decide))
    have hE := abundance_eq_of_balance hP E
    rw [← Finset.prod_sdiff (f := W) hC'P] at hE
    have hUpper : (2 : ℚ) ≤ seedRatio 382 78 * (∏ x ∈ C', W x) *
        ((∏ v ∈ available, B (floor v)) * extendedPureTailBound 4700000000000000000000) := by
      rw [← hE]
      have hCorePos : 0 ≤ ∏ x ∈ C', W x := Finset.prod_nonneg fun x _ => zero_le_one.trans (weight_one x)
      have hOutsidePos : 0 ≤ ∏ x ∈ P \ C', W x := Finset.prod_nonneg fun x _ => zero_le_one.trans (weight_one x)
      rw [mul_comm (∏ x ∈ P \ C', W x), ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) hCorePos) hOutside
        hOutsidePos (mul_nonneg (seedRatio_nonneg _ _) hCorePos)
    rw [hUnion] at hUpper
    exact (not_lt_of_ge hUpper) (weighted_short_fourth_cap hb hPair hrList hqr hqSmall hrSmall hDisjoint)
  obtain ⟨hsNe, hsOld⟩ := Finset.mem_erase.mp hsList
  obtain ⟨hWindow, hsFloor⟩ := Finset.mem_filter.mp hsOld
  have hsSecond : s ∈ secondCandidates b := by
    rcases Finset.mem_union.mp hWindow with hLow | hHigh
    · exact (Finset.mem_insert.mp (show s ∈ thirdCandidates b from hLow)).resolve_left hsNe
    · have checked : ∀ b ∈ partners, ∀ x ∈ highCoreCandidates b, 6700000000000000000000 ≤ x := by
        decide +kernel
      exact ((not_lt_of_ge (checked b hb s hHigh)) (hsCut.trans (by decide))).elim
  exact ⟨p, hp, q, hq, r, hr, s, hs, hPair, hrList, hpq, hqr, hrs, hrHi, hsCut,
    hFirst, hSecond, hThird, hFourth, Finset.mem_filter.mpr ⟨hsSecond, hsFloor, hsCut⟩, hSupport⟩

end OMA.Erdos1052Z11ShortFourthExterior
