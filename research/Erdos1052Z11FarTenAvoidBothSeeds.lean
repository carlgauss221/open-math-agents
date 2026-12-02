import Erdos1052Z11FarTenthPrimeAvoidsSeeds
import Erdos1052Z11NearElevenWideRemainingWindow
import Erdos1052Z11FarTwoParentShortBlock
import Erdos1052Z11AtMostTenLargeAtTwenty

namespace OMA.Erdos1052Z11FarTenAvoidBothSeeds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarTwentyTenthMinimum (core45_far_twenty_tenth_minimum_in_catalog)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarTenthShapeCatalog (farTenthShapeList)
open OMA.Erdos1052Z11FarTwoParentShortBlock (far_nine_mem_tenth_shape)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck
  (nearElevenWidePrimeRange mem_near_eleven_wide_prime_range)
open OMA.Erdos1052Z11NearElevenWideRemainingWindow (core45_nine_eleven_half_in_wide_prime_window)
open OMA.Erdos1052Z11FarTenthPrimeAvoidsSeeds (far_tenth_catalog_prime_avoids_both_seeds)

set_option Elab.async false
set_option maxRecDepth 19000
set_option maxHeartbeats 11000000

/-- Both seeds avoid the ten least exteriors of the far nine-large profile.
The only small exterior that can divide either seed is the eleventh. -/
theorem core45_far_nine_seed_small_support_card_le_one {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let X := 2 ^ padicValNat 2 n + 1
    let Y := 1 + 11 ^ n.factorization 11
    T.card ≤ 20 → G.card = 9 →
      (∃ U ⊆ S, U.card = 9 ∧ (∀ q ∈ U, q ∈ farNinePrimeList) ∧
        ∃ x ∈ S \ U, x ∈ farTenthShapeList ∧ (∀ q ∈ U, q < x) ∧
          (∀ q ∈ T \ U, x ≤ q) ∧ (S \ insert x U).card = 1 ∧
          (∀ q ∈ insert x U, ¬ q ∣ X ∧ ¬ q ∣ Y)) ∧
      (S.filter (fun q => q ∣ X ∨ q ∣ Y)).card ≤ 1 := by
  intro P T S G X Y hCount hNine
  let s := padicValNat 2 n / 2
  let t := n.factorization 11 / 2
  have hm : 2 * s = padicValNat 2 n := by dsimp only [s]; omega
  have he : 2 * t = n.factorization 11 := by dsimp only [t]; omega
  obtain ⟨hsPrime,hsLo,hsHi⟩ := core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount
  have hsBounds : 2503 ≤ s ∧ s ≤ 106835 := ⟨hsLo,hsHi⟩
  have hs : s ∈ nearElevenWidePrimeRange 2503 104333 :=
    (mem_near_eleven_wide_prime_range (by omega : s ≤ 245817)).mpr ⟨hsLo,by omega,hsPrime⟩
  have ht : t ∈ nearElevenWidePrimeRange 191 245627 :=
    core45_nine_eleven_half_in_wide_prime_window h hS hm4 he4 hb hCore hCount hNine
  obtain ⟨U,hUS,hUCard,hUCatalog,hOrder,x,hxS,hxMin,hxCatalog⟩ :=
    core45_far_twenty_tenth_minimum_in_catalog h hS hm4 he4 hb hCore hAbsent hCount hNine
  let V := insert x U
  have hVS : V ⊆ S := Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hxS).1,hUS⟩
  have hTen : V.card = 10 := by
    dsimp only [V]
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hxS).2,hUCard]
  have hProfile := (core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).2.2.1
  have hEleven : S.card = 11 := by change S.card = 20 - G.card at hProfile; omega
  have hOnly : (S \ V).card = 1 := by rw [Finset.card_sdiff_of_subset hVS,hEleven,hTen]
  have hAvoid (q : ℕ) (hq : q ∈ V) : ¬ q ∣ X ∧ ¬ q ∣ Y := by
    have hqT : q ∈ T := Finset.mem_of_mem_filter _ (hVS hq)
    have hqPrime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hqT).1))
    have hqCatalog : q ∈ farTenthShapeList := by
      rcases Finset.mem_insert.mp hq with rfl | hqU
      · exact hxCatalog
      · exact far_nine_mem_tenth_shape (hUCatalog q hqU)
    obtain ⟨hNoX,hNoY⟩ := far_tenth_catalog_prime_avoids_both_seeds hqPrime hqCatalog hs ht
    exact ⟨by simpa only [X,hm,Nat.add_comm 1] using hNoX,by simpa only [Y,he] using hNoY⟩
  have hSubset : S.filter (fun q => q ∣ X ∨ q ∣ Y) ⊆ S \ V := by
    intro q hq
    obtain ⟨hqS,hqSeed⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_sdiff.mpr ⟨hqS,fun hqV => hqSeed.elim (hAvoid q hqV).1 (hAvoid q hqV).2⟩
  exact ⟨⟨U,hUS,hUCard,hUCatalog,x,hxS,hxCatalog,fun q hq => hOrder q hq x hxS,
    hxMin,hOnly,hAvoid⟩,(Finset.card_le_card hSubset).trans_eq hOnly⟩

#print axioms core45_far_nine_seed_small_support_card_le_one

end OMA.Erdos1052Z11FarTenAvoidBothSeeds
