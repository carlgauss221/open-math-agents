import Erdos1052Z11ExcludeNearExactTen
import Erdos1052Z11NearFiveElevenOrderChecks
import Erdos1052Z11FarSmallElevenProductAtTwenty
import Erdos1052Z11NearSixteenTwelveWithClose
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSmallElevenProductAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFifthCandidateCases (near_fifth_exterior_cases)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearSixteenTwelveWithClose (close_prime_bounds)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthTable)
open OMA.Erdos1052Z11NearFiveElevenOrderChecks
  (near_five_catalog_gt_122 near_five_catalog_eleven_not_dvd)
open OMA.Erdos1052Z11FarSmallElevenProductAtTwenty (small_seed_product_le_of_avoiding_prefix)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open private first_five_covered from Erdos1052Z11ExcludeNearExactTen
open private mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1024

/-- The close prime and the unconditional five-minimum prefix are six small
exteriors covered by the close-profile catalogs. -/
theorem core45_near_six_small_exteriors_catalog {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    ∃ U ⊆ S, U.card = 6 ∧ ∀ p ∈ U, p = c ∨ p ∈ beforeSixthTable b c := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let D := insert c C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  change ∃ U ⊆ S, U.card = 6 ∧ ∀ p ∈ U, p = c ∨ p ∈ beforeSixthTable b c
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList,
      hpq, hqr, hrs, hst, _, htHi, _, _, _, _, _⟩ :=
    near_fifth_exterior_cases h hS hm4 he4 hb hCore hc hcD
  have hcHi : c ≤ 41 * 10 ^ 18 := (close_prime_bounds hc).2.1.trans (by decide +kernel)
  let xs : List ℕ := [p, q, r, s, t]
  let V := xs.toFinset
  let U := insert c V
  have hVShape : V = ({p, q, r, s, t} : Finset ℕ) := by
    ext x
    simp [V, xs]
  have hOrder : xs.Pairwise (· < ·) := by
    simp [xs]
    omega
  have hDistinct : xs.Nodup := hOrder.imp ne_of_lt
  have hD1 : D ⊆ insert p D := Finset.subset_insert p D
  have hD2 := hD1.trans (Finset.subset_insert q (insert p D))
  have hD3 := hD2.trans (Finset.subset_insert r (insert q (insert p D)))
  have hD4 := hD3.trans (Finset.subset_insert s (insert r (insert q (insert p D))))
  have hVOuter : V ⊆ P \ D := by
    intro x hx
    rw [hVShape] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hp
    · exact mem_base_tail hD1 hq
    · exact mem_base_tail hD2 hr
    · exact mem_base_tail hD3 hs
    · exact mem_base_tail hD4 ht
  have hcOut : c ∉ V := fun hcV =>
    (Finset.mem_sdiff.mp (hVOuter hcV)).2 (Finset.mem_insert_self _ _)
  obtain ⟨hcC, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  have hcT : c ∈ T := Finset.mem_sdiff.mpr ⟨hcP, hcC⟩
  have hUS : U ⊆ S := by
    intro x hx
    apply Finset.mem_filter.mpr
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨hcT, hcHi.trans (by decide +kernel)⟩
    · refine ⟨mem_base_tail (Finset.subset_insert c C) (hVOuter hx), ?_⟩
      have htSmall : t < 10 ^ 45 := htHi.trans_le (by decide +kernel)
      rw [hVShape] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  have hVCard : V.card = 5 := List.toFinset_card_of_nodup hDistinct
  have hUCard : U.card = 6 := by
    dsimp only [U]
    rw [Finset.card_insert_of_notMem hcOut, hVCard]
  refine ⟨U, hUS, hUCard, ?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with hEq | hx
  · exact Or.inl hEq
  · exact Or.inr (first_five_covered hb hc hpList hqList hrList hsList htList (hVShape ▸ hx))

/-- In the five-large close profile, none of the six short exterior primes
divides the normalized eleven seed. -/
theorem core45_near_small_eleven_product_le_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 5 → (e / 2).Prime → e / 2 ≤ 22891 →
      (∏ p ∈ S.filter (fun p => p ∣ (1 + 11 ^ e) / 122), p) ≤ 10 ^ 405 := by
  intro P T S G e hCount hG htPrime htHi
  change e % 4 = 2 at he4
  obtain ⟨U, hUS, hUCard, hCat⟩ :=
    core45_near_six_small_exteriors_catalog h hS hm4 he4 hb hCore hc hcD
  change U ⊆ S at hUS
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSize : S.card ≤ U.card + 9 := by omega
  have htLo : 191 ≤ e / 2 := by
    have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at hCases
    omega
  have htOdd : Odd (e / 2) := Nat.odd_iff.mpr (by omega)
  have heEq : 2 * (e / 2) = e := by omega
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hAvoid (p : ℕ) (hp : p ∈ U) : ¬ p ∣ (1 + 11 ^ e) / 122 := by
    intro hDvd
    have hpList := hCat p hp
    have hpP : p ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hUS hp)).1).1
    have hpPrime := (hP p hpP).1
    have hpBig : 122 < p := near_five_catalog_gt_122 hb hc hpList
    have hpRaw := (eleven_normalized_dvd_iff he4 hpPrime hpBig).mp hDvd
    rw [← heEq] at hpRaw
    have hOrder := four_mul_index_dvd_prime_sub_one_of_eleven_seed hpPrime (by omega)
      htPrime htOdd hpRaw
    exact near_five_catalog_eleven_not_dvd hb hc hpList htPrime htLo htHi hOrder hpRaw
  exact small_seed_product_le_of_avoiding_prefix hUS hSize (fun p hp => (Finset.mem_filter.mp hp).2) hAvoid

#print axioms core45_near_six_small_exteriors_catalog
#print axioms core45_near_small_eleven_product_le_at_twenty

end OMA.Erdos1052Z11NearSmallElevenProductAtTwenty
