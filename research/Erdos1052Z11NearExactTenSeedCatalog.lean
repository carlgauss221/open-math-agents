import Erdos1052Z11NearExactTenSixthCandidateCases
import Erdos1052Z11TwelveSeedCancellation
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSeedCatalog

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreCandidates)
open OMA.Erdos1052Z11NearFifthSourceCandidates (nearFifthSourceCandidates)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases
  (nearExactTenSixthCandidates nearExactTenSixthCoreCandidates)
open OMA.Erdos1052Z11NearExactTenSixthSourceCandidates (nearExactTenSixthSourceCandidates)
open OMA.Erdos1052Z11NearEightCandidates (nearEightCandidates nearEightCoreCandidates)
open OMA.Erdos1052Z11TwelveSeedResiduals (elevenSeed)
open private sourceCandidateAt passesSourceSieve from Erdos1052Z11NearExactTenSixthSourceCandidates
open private coprime_seeds_of_not_one_mod_four from Erdos1052Z11TwelveSeedCancellation

set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
set_option exponentiation.threshold 2048

/-- The unfiltered union of the four early exterior catalogs. -/
def basesBeforeFifth (b c : ℕ) : Finset ℕ :=
  (nearMinimumCandidates b c ∪ nearEightCandidates b c 3) ∪ nearEightCandidates b c 4

/-- An upper cover for each of the first five exterior primes. -/
def basesBeforeSixth (b c : ℕ) : Finset ℕ :=
  (basesBeforeFifth b c ∪ nearFifthHighCoreCandidates b c) ∪
    (basesBeforeFifth b c).biUnion nearFifthSourceCandidates

/-- When a sixth candidate is 1 modulo 4, its successor has exactly one factor of 2. -/
def oneTwoSources (d : ℕ) : Finset ℕ :=
  ((List.range 9).filterMap (sourceCandidateAt d 1)).toFinset

/-- This catalog covers all possible prime seed divisors through the sixth minimum. -/
def seedCatalog (b c : ℕ) : Finset ℕ :=
  (((insert c (coreWith2179742219647188991 b) ∪ basesBeforeSixth b c) ∪
    nearExactTenSixthCoreCandidates b c) ∪ (basesBeforeSixth b c).biUnion oneTwoSources).filter
      (fun x => x % 4 = 1)

private theorem second_mem {b c p q : ℕ} (hq : q ∈ nearSecondCandidates b c p) :
    q ∈ basesBeforeFifth b c := by
  unfold nearSecondCandidates at hq
  have hq := (Finset.mem_filter.mp hq).1
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  rcases Finset.mem_union.mp hq with hCore | hSource
  · exact Finset.mem_union_left _ hCore
  · obtain ⟨dx, hdx, hq⟩ := Finset.mem_image.mp hSource
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨dx, (Finset.mem_filter.mp hdx).1, hq⟩)

private theorem third_mem {b c p q r : ℕ} (hr : r ∈ nearThirdCandidates b c p q) :
    r ∈ basesBeforeFifth b c := by
  unfold nearThirdCandidates at hr
  have hr := (Finset.mem_filter.mp hr).1
  apply Finset.mem_union_right
  rcases Finset.mem_union.mp hr with hCore | hSource
  · exact Finset.mem_union_left _ hCore
  · obtain ⟨dx, hdx, hr⟩ := Finset.mem_image.mp hSource
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨dx, (Finset.mem_filter.mp hdx).1, hr⟩)

private theorem fourth_mem {b c p q r s : ℕ} (hs : s ∈ nearFourthCandidates b c p q r) :
    s ∈ basesBeforeFifth b c := by
  unfold nearFourthCandidates at hs
  have hs := (Finset.mem_filter.mp hs).1
  apply Finset.mem_union_right
  rcases Finset.mem_union.mp hs with hCore | hSource
  · exact Finset.mem_union_left _ hCore
  · obtain ⟨dx, hdx, hs⟩ := Finset.mem_image.mp hSource
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨dx, (Finset.mem_filter.mp hdx).1, hs⟩)

private theorem one_two_of_sixth_source {d x : ℕ}
    (hx : x ∈ nearExactTenSixthSourceCandidates d) (hmod : x % 4 = 1) :
    x ∈ oneTwoSources d := by
  unfold nearExactTenSixthSourceCandidates at hx
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
  obtain ⟨j, hj, hx⟩ := List.mem_filterMap.mp hi
  have hpow : i + 1 = 1 := by
    dsimp only [sourceCandidateAt] at hx
    split at hx
    next h =>
      simp only [Option.some.injEq] at hx
      have hpos : 0 < 2 ^ (i + 1) * 11 ^ j * d := by
        rw [← hx] at hmod
        omega
      have hEq : x + 1 = 2 ^ (i + 1) * 11 ^ j * d := by omega
      by_contra hne
      have hdiv : 4 ∣ 2 ^ (i + 1) * 11 ^ j * d := by
        apply dvd_mul_of_dvd_left _ d
        apply dvd_mul_of_dvd_left _ (11 ^ j)
        exact Nat.pow_dvd_pow 2 (by omega : 2 ≤ i + 1)
      rw [← hEq, Nat.dvd_iff_mod_eq_zero] at hdiv
      omega
    next => simp at hx
  rw [hpow] at hx
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨j, hj, hx⟩)

theorem seed_catalog_covers_prefix {b c p q r s t u x : ℕ}
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hu : u ∈ nearExactTenSixthCandidates b c p q r s t)
    (hx : x ∈ insert u (insert t (insert s (insert r (insert q
      (insert p (insert c (coreWith2179742219647188991 b))))))))
    (hxMod : x % 4 = 1) : x ∈ seedCatalog b c := by
  have hp' : p ∈ basesBeforeFifth b c := Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  have hq' := second_mem hq
  have hr' := third_mem hr
  have hs' := fourth_mem hs
  have hBase (d : ℕ) (hd : d ∈ basesBeforeFifth b c) : d ∈ basesBeforeSixth b c :=
    Finset.mem_union_left _ (Finset.mem_union_left _ hd)
  have ht' : t ∈ basesBeforeSixth b c := by
    unfold nearFifthCandidates at ht
    rcases Finset.mem_union.mp (Finset.mem_filter.mp ht).1 with hCore | hSource
    · rcases Finset.mem_union.mp hCore with hCore | hExtra
      · exact hBase t (Finset.mem_union_right _ (Finset.mem_union_left _ hCore))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hExtra)
    · obtain ⟨d, hd, htd⟩ := Finset.mem_biUnion.mp hSource
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨d, ?_, htd⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      exacts [hp', hq', hr', hs']
  apply Finset.mem_filter.mpr
  refine ⟨?_, hxMod⟩
  simp only [Finset.mem_insert] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hc | hCore
  · unfold nearExactTenSixthCandidates at hu
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hu).1 with hCore | hSource
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hCore)
    · obtain ⟨d, hd, hSource⟩ := Finset.mem_biUnion.mp hSource
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨d, ?_, one_two_of_sixth_source hSource hxMod⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      exacts [hBase _ hp', hBase _ hq', hBase _ hr', hBase _ hs', ht']
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht'))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hBase _ hs')))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hBase _ hr')))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hBase _ hq')))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hBase _ hp')))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert.mpr (Or.inl hc))))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert.mpr (Or.inr hCore))))

theorem seed_divisor_mod_four {m e x : ℕ} (hx : x.Prime) (hx2 : x ≠ 2)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hd : x ∣ (2 ^ m + 1) ∨ x ∣ elevenSeed e) :
    x % 4 = 1 := by
  by_contra h
  have hc := coprime_seeds_of_not_one_mod_four hx hx2 h (by omega : m % 2 = 0)
    (by omega : e % 2 = 0)
  rcases hd with hd | hd
  · exact (hx.coprime_iff_not_dvd.mp hc.symm) (dvd_mul_of_dvd_left hd _)
  · exact (hx.coprime_iff_not_dvd.mp hc.symm) (dvd_mul_of_dvd_right hd _)

end OMA.Erdos1052Z11NearExactTenSeedCatalog
