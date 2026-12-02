import Erdos1052Z11NearSmallElevenProductAtTwenty
import Erdos1052Z11Core45TwentyNoLargeEleven
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeElevenSupportAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11Core45TwentyNoLargeEleven (core45_small_binary_budget_without_large_eleven)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarNinePrimeSeedExclusions (far_nine_prime_eleven_not_dvd)
open OMA.Erdos1052Z11FarSmallElevenProductAtTwenty (core45_far_nine_small_exteriors_catalog)
open OMA.Erdos1052Z11NearFiveElevenOrderChecks
  (near_five_catalog_gt_122 near_five_catalog_eleven_not_dvd)
open OMA.Erdos1052Z11NearSmallElevenProductAtTwenty (core45_near_six_small_exteriors_catalog)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 1024

/-- At most fourteen small exteriors force a large prime divisor of the
normalized eleven seed. -/
theorem core45_eleven_support_of_small_card_le_fourteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    (T.filter (fun p => p ≤ 10 ^ 45)).card ≤ 14 → 1 ≤ E.card := by
  intro P T G Y E hSCard
  by_contra hE
  have hECard : E.card = 0 := by omega
  have hEEmpty := Finset.card_eq_zero.mp hECard
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  change S.card ≤ 14 at hSCard
  have hFactorCard : 9 ≤ (S.filter (fun p => p ∣ Y)).card :=
    (core45_small_binary_budget_without_large_eleven h hS hm4 he4 hb hCore hECard).1
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let H := T.filter (fun p => p ∣ Y)
  have hYDiv : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hYProduct : (∏ p ∈ H, p) = Y := prime_divisor_filter_product_eq hPrime hYDiv
  have hHS : H ⊆ S := by
    intro p hp
    obtain ⟨hpT, hpY⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpT, ?_⟩
    by_contra! hpLarge
    have hpE : p ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpLarge⟩, hpY⟩
    rw [hEEmpty] at hpE
    exact Finset.notMem_empty p hpE
  have hYUpper : Y ≤ 10 ^ 630 := calc
    Y = ∏ p ∈ H, p := hYProduct.symm
    _ ≤ ∏ _p ∈ H, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp (hHS hp)).2
    _ = ((10 : ℕ) ^ 45) ^ H.card := by simp
    _ ≤ ((10 : ℕ) ^ 45) ^ 14 := Nat.pow_le_pow_right (by decide) ((Finset.card_le_card hHS).trans hSCard)
    _ = _ := by decide +kernel
  let e := n.factorization 11
  have heLoCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
  change e = 382 ∨ e = 386 ∨ 838 ≤ e at heLoCases
  change e % 4 = 2 at he4
  have heUpper : e < 838 := by
    by_contra! heHigh
    have hBound : 10 ^ 630 < (1 + (11 : ℕ) ^ 838) / 122 := by decide +kernel
    have hMono : (1 + (11 : ℕ) ^ 838) / 122 ≤ Y := Nat.div_le_div_right
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) heHigh) 1)
    exact (hBound.trans_le hMono).not_ge hYUpper
  have heCases : e = 382 ∨ e = 386 := by omega
  have htPrime : (e / 2).Prime := by
    rcases heCases with he | he
    · rw [he]
      decide
    · rw [he]
      decide
  have htLo : 191 ≤ e / 2 := by omega
  have htHi : e / 2 ≤ 193 := by omega
  have htOdd : Odd (e / 2) := Nat.odd_iff.mpr (by omega)
  have heEq : 2 * (e / 2) = e := by omega
  have avoidSeed {p : ℕ} (hpS : p ∈ S) (hpBig : 122 < p)
      (hCheck : 4 * (e / 2) ∣ p - 1 → ¬ p ∣ 1 + 11 ^ (2 * (e / 2))) : ¬ p ∣ Y := by
    intro hDvd
    have hpPrime := hPrime p (Finset.mem_filter.mp hpS).1
    have hpRaw := (eleven_normalized_dvd_iff he4 hpPrime hpBig).mp hDvd
    rw [← heEq] at hpRaw
    have hpOrder := four_mul_index_dvd_prime_sub_one_of_eleven_seed hpPrime (by omega)
      htPrime htOdd hpRaw
    exact hCheck hpOrder hpRaw
  have rejectPrefix {U : Finset ℕ} (hUS : U ⊆ S) (hLarge : 6 ≤ U.card)
      (hAvoid : ∀ p ∈ U, ¬ p ∣ Y) : False := by
    have hOutside : S.filter (fun p => p ∣ Y) ⊆ S \ U := by
      intro p hp
      obtain ⟨hpS, hpY⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hAvoid p hpU hpY⟩
    have hBound := Finset.card_le_card hOutside
    rw [Finset.card_sdiff_of_subset hUS] at hBound
    omega
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    obtain ⟨U, hUS, hUCard, hCat⟩ := core45_near_six_small_exteriors_catalog h hS hm4 he4 hb hCore hc hcD
    refine rejectPrefix hUS (by omega) ?_
    intro p hp
    have hpCat := hCat p hp
    exact avoidSeed (hUS hp) (near_five_catalog_gt_122 hb hc hpCat)
      (near_five_catalog_eleven_not_dvd hb hc hpCat htPrime htLo (htHi.trans (by decide)))
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hClose ⟨c, hc, hcD⟩
    obtain ⟨U, hUS, hUCard, hCat⟩ := core45_far_nine_small_exteriors_catalog h hS hm4 he4 hb hCore hAbsent
    have hFloor : farNinePrimeList.all (fun p => decide ((122 : ℕ) < p)) = true := by decide +kernel
    refine rejectPrefix hUS (by omega) ?_
    intro p hp
    have hpCat := hCat p hp
    refine avoidSeed (hUS hp) (of_decide_eq_true (List.all_eq_true.mp hFloor p hpCat)) ?_
    intro hpOrder hpRaw
    exact far_nine_prime_eleven_not_dvd p hpCat (e / 2) htPrime htLo (htHi.trans_lt (by decide))
      hpOrder (by simpa only [Nat.add_comm] using hpRaw)

/-- With six large exteriors and at most twenty exteriors in total, the
normalized eleven seed has a large prime divisor. -/
theorem core45_six_large_eleven_support_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 6 → 1 ≤ E.card := by
  intro P T G Y E hCount hG
  have hPartition : (T.filter (fun p => p ≤ 10 ^ 45)).card + G.card = T.card := by
    simpa only [G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSmall : (T.filter (fun p => p ≤ 10 ^ 45)).card ≤ 14 := by omega
  exact core45_eleven_support_of_small_card_le_fourteen h hS hm4 he4 hb hCore hSmall

#print axioms core45_eleven_support_of_small_card_le_fourteen
#print axioms core45_six_large_eleven_support_at_twenty

end OMA.Erdos1052Z11SixLargeElevenSupportAtTwenty
