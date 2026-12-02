import Erdos1052Z11FarTwentyTenthMinimum
import Erdos1052Z11FarNineCatalogCompositeEleven
import Erdos1052Z11FarTenthCatalogCompositeEleven
import Erdos1052Z11FarNineCompositeShortBlockRequiresSmall

namespace OMA.Erdos1052Z11FarNineCompositeElevenLastSmall

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11CompositeElevenHalfAtTwenty (core45_eleven_half_cases_at_twenty)
open OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty (seedAt)
open OMA.Erdos1052Z11CompositeElevenShortBlocks (compositeElevenShortBlockIndices)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarTenthShapeCatalog (farTenthShapeList)
open OMA.Erdos1052Z11FarTwentyTenthMinimum (core45_far_twenty_tenth_minimum_in_catalog)
open OMA.Erdos1052Z11FarNineCatalogCompositeEleven (far_nine_catalog_not_dvd_composite_eleven)
open OMA.Erdos1052Z11FarTenthCatalogCompositeEleven (far_tenth_catalog_not_dvd_composite_eleven)
open OMA.Erdos1052Z11FarNineCompositeShortBlockRequiresSmall
  (core45_far_nine_composite_requires_small_short_block)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

/-- The eleventh small exterior is the only small divisor of the normalized
composite eleven seed in the far nine-large profile, and supplies a short block. -/
theorem core45_far_nine_composite_eleven_last_small {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let t := e / 2
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 9 → ¬ t.Prime →
      ∃ U ⊆ S, U.card = 9 ∧ (∀ q ∈ U, q ∈ farNinePrimeList) ∧
        ∃ x ∈ S \ U, x ∈ farTenthShapeList ∧ (∀ q ∈ T \ U, x ≤ q) ∧
          ∃ p ∈ S, S \ insert x U = {p} ∧ (∀ q ∈ insert x U, q < p) ∧
            S.filter (fun q => q ∣ Y) = {p} ∧ Y = p * (∏ q ∈ E, q) ∧
            ∃ i ∈ compositeElevenShortBlockIndices, i ∣ t ∧ p ∣ seedAt i := by
  intro P T S G e t Y E hCount hNine hComp
  have he : 2 * t = e := by change e % 4 = 2 at he4; dsimp only [t]; omega
  have ht := (core45_eleven_half_cases_at_twenty h hS hm4 he4 hb hCore hCount).resolve_left hComp
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  obtain ⟨U,hUS,hUCard,hUCatalog,hUOrder,x,hxS,hxMin,hxCatalog⟩ :=
    core45_far_twenty_tenth_minimum_in_catalog h hS hm4 he4 hb hCore hAbsent hCount hNine
  change U ⊆ S at hUS
  have hxNotU := (Finset.mem_sdiff.mp hxS).2
  have hxS' := (Finset.mem_sdiff.mp hxS).1
  have hPrefixS : insert x U ⊆ S := Finset.insert_subset_iff.mpr ⟨hxS',hUS⟩
  have hPrefixCard : (insert x U).card = 10 := by
    rw [Finset.card_insert_of_notMem hxNotU,hUCard]
  obtain ⟨_,_,hSmallCount,_,_⟩ :=
    core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  have hSCard : S.card = 11 := by change S.card = 20 - G.card at hSmallCount; omega
  have hLeftCard : (S \ insert x U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hPrefixS,hSCard,hPrefixCard]
  have h122 : 122 ∣ 1 + (11 : ℕ) ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : Y ∣ 1 + 11 ^ e := Nat.div_dvd_of_dvd h122
  have hNoPrefix (q : ℕ) (hq : q ∈ insert x U) : ¬ q ∣ Y := by
    have hqPrime := hPrime q (Finset.mem_of_mem_filter _ (hPrefixS hq))
    intro hqY
    have hqRaw : q ∣ 1 + 11 ^ (2 * t) := he.symm ▸ hqY.trans hYRaw
    rcases Finset.mem_insert.mp hq with rfl | hqU
    · exact far_tenth_catalog_not_dvd_composite_eleven hqPrime hxCatalog ht hqRaw
    · exact far_nine_catalog_not_dvd_composite_eleven hqPrime (hUCatalog q hqU) ht hqRaw
  obtain ⟨i,hi,hiDvd,p,hpS,hpBlock,hpY⟩ :=
    core45_far_nine_composite_requires_small_short_block h hS hm4 he4 hb hCore hAbsent
      hCount hNine hComp
  have hpLeft : p ∈ S \ insert x U :=
    Finset.mem_sdiff.mpr ⟨hpS,fun hp => hNoPrefix p hp hpY⟩
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hLeftCard
  have hpq : p = q := by rw [hq] at hpLeft; exact Finset.mem_singleton.mp hpLeft
  have hOnly := hpq.symm ▸ hq
  have hpNotPrefix := (Finset.mem_sdiff.mp hpLeft).2
  have hpNotU : p ∉ U := fun hpU => hpNotPrefix (Finset.mem_insert_of_mem hpU)
  have hpT := Finset.mem_of_mem_filter _ hpS
  have hLast (q : ℕ) (hq : q ∈ insert x U) : q < p := by
    rcases Finset.mem_insert.mp hq with rfl | hqU
    · exact lt_of_le_of_ne (hxMin p (Finset.mem_sdiff.mpr ⟨hpT,hpNotU⟩))
        (fun hEq => hpNotPrefix (hEq ▸ Finset.mem_insert_self _ U))
    · exact hUOrder q hqU p (Finset.mem_sdiff.mpr ⟨hpS,hpNotU⟩)
  have hSmallSupport : S.filter (fun q => q ∣ Y) = {p} := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hqS,hqY⟩
      have hq := Finset.mem_sdiff.mpr ⟨hqS,fun hqP => hNoPrefix q hqP hqY⟩
      rw [hOnly] at hq
      exact Finset.mem_singleton.mp hq
    · rintro rfl
      exact ⟨hpS,hpY⟩
  have hpSmall := (Finset.mem_filter.mp hpS).2
  have hSupport : T.filter (fun q => q ∣ Y) = insert p E := by
    ext q
    simp only [E,G,Finset.mem_insert,Finset.mem_filter]
    constructor
    · rintro ⟨hqT,hqY⟩
      by_cases hqLarge : 10 ^ 45 < q
      · exact Or.inr ⟨⟨hqT,hqLarge⟩,hqY⟩
      · apply Or.inl
        have hq : q ∈ S.filter (fun q => q ∣ Y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqT,Nat.le_of_not_gt hqLarge⟩,hqY⟩
        rw [hSmallSupport] at hq
        exact Finset.mem_singleton.mp hq
    · rintro (rfl | ⟨⟨hqT,_⟩,hqY⟩)
      · exact ⟨hpT,hpY⟩
      · exact ⟨hqT,hqY⟩
  have hpNotE : p ∉ E := fun hpE =>
    hpSmall.not_gt (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hpE)).2
  have hYDvd : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y ((2 ^ padicValNat 2 n + 1) / 5)).trans
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hProduct := prime_divisor_filter_product_eq hPrime hYDvd
  rw [hSupport,Finset.prod_insert hpNotE] at hProduct
  exact ⟨U,hUS,hUCard,hUCatalog,x,hxS,hxCatalog,hxMin,p,hpS,hOnly,hLast,
    hSmallSupport,hProduct.symm,i,hi,hiDvd,hpBlock⟩

#print axioms core45_far_nine_composite_eleven_last_small

end OMA.Erdos1052Z11FarNineCompositeElevenLastSmall
