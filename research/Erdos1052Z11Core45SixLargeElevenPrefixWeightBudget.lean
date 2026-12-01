import Erdos1052Z11Core45SixLargeIndexCases
import Erdos1052Z11SixLargePrefixWeightCaps
import Erdos1052Z11FarSmallElevenProductAtTwenty
import Erdos1052Z11NearSmallElevenProductAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11FarNinePrimeSeedExclusions (far_nine_prime_eleven_not_dvd)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarSmallElevenProductAtTwenty (core45_far_nine_small_exteriors_catalog)
open OMA.Erdos1052Z11NearSmallElevenProductAtTwenty (core45_near_six_small_exteriors_catalog)
open OMA.Erdos1052Z11NearFiveElevenOrderChecks (near_five_catalog_gt_122 near_five_catalog_eleven_not_dvd)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList beforeSixthTable)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11SixLargePrefixWeightCaps
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 15000
set_option maxHeartbeats 10000000

private theorem weight_le_of_disjoint_prefix {S A U : Finset ℕ} {w : ℕ → ℕ} {C : ℕ}
    (hAS : A ⊆ S) (hUS : U ⊆ S) (hAU : Disjoint A U) (hCard : S.card ≤ 14)
    (hA : (∑ p ∈ A, w p) ≤ C) (hU : ∀ p ∈ U, w p = 1)
    (hSmall : ∀ p ∈ S, w p ≤ 150) :
    (∑ p ∈ S, w p) + 149 * U.card ≤ C + 150 * (14 - A.card) := by
  have hSub : A ∪ U ⊆ S := Finset.union_subset hAS hUS
  have hSum := Finset.sum_sdiff (f := w) hSub
  rw [Finset.sum_union hAU] at hSum
  have hOtherCard := Finset.card_sdiff_of_subset hSub
  rw [Finset.card_union_of_disjoint hAU] at hOtherCard
  have hTotalCard := Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hAU] at hTotalCard
  have hOther : (∑ p ∈ S \ (A ∪ U), w p) ≤ (S \ (A ∪ U)).card * 150 := calc
    _ ≤ ∑ _p ∈ S \ (A ∪ U), (150 : ℕ) :=
      Finset.sum_le_sum fun p hp => hSmall p (Finset.mem_sdiff.mp hp).1
    _ = _ := by simp
  have hUWeight : (∑ p ∈ U, w p) = U.card := calc
    _ = ∑ _p ∈ U, (1 : ℕ) := Finset.sum_congr rfl hU
    _ = _ := by simp
  omega

/-- In the short eleven half-index window, the small eleven factors avoid
the short exterior prefixes. Account separately for their weight-one contributions. -/
theorem core45_six_large_eleven_prefix_weight_budget {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let U := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 6 → (e / 2).Prime → e / 2 ≤ 487 →
      ((∑ p ∈ S, padicValNat 2 (p + 1)) + 149 * U.card ≤ 1602) ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) → (∑ p ∈ S, padicValNat 2 (p + 1)) + 149 * U.card ≤ 1370) := by
  intro P T S G e U hCount hG htPrime htHi
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change e % 4 = 2 at he4
  have hCard : S.card ≤ 14 := by
    have hPart : S.card + G.card = T.card := by
      simpa only [S, G, not_le] using
        Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
    omega
  have hUS : U ⊆ S := Finset.filter_subset _ _
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hSmall (p : ℕ) (hp : p ∈ S) : w p ≤ 150 :=
    binary_weight_le_of_bound (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2) (by decide +kernel)
  have h122 : 122 ∣ (1 + 11 ^ e : ℕ) := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hURaw (p : ℕ) (hp : p ∈ U) : p ∣ 1 + 11 ^ e :=
    (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd h122)
  have hUWeight (p : ℕ) (hp : p ∈ U) : w p = 1 := by
    obtain ⟨hpPrime, hpTwo⟩ := hP p (hSP (hUS hp))
    exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
      (by simpa only [Nat.add_comm] using hURaw p hp)
  have htLo : 191 ≤ e / 2 := by
    have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at hCases
    omega
  have htOdd : Odd (e / 2) := Nat.odd_iff.mpr (by omega)
  have heEq : 2 * (e / 2) = e := by omega
  have hRaw (p : ℕ) (hp : p ∈ U) : p ∣ 1 + (11 : ℕ) ^ (2 * (e / 2)) := by
    rw [heEq]
    exact hURaw p hp
  have hOrder (p : ℕ) (hp : p ∈ U) (hFloor : 122 < p) : 4 * (e / 2) ∣ p - 1 :=
    four_mul_index_dvd_prime_sub_one_of_eleven_seed (hP p (hSP (hUS hp))).1
      (by omega) htPrime htOdd (hRaw p hp)
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
      (∑ p ∈ S, w p) + 149 * U.card ≤ 1370 := by
    obtain ⟨A, hAS, hACard, hCat⟩ := core45_far_nine_small_exteriors_catalog h hS hm4 he4 hb hCore hAbsent
    change A ⊆ S at hAS
    have hA := far_six_large_prefix_binary_weight_le hACard.le hCat
    have hFloor : farNinePrimeList.all (fun p => decide ((122 : ℕ) < p)) = true := by decide +kernel
    have hSep : Disjoint A U := Finset.disjoint_left.mpr fun p hpA hpU => by
      have hpList := hCat p hpA
      have hpFloor : 122 < p := of_decide_eq_true (List.all_eq_true.mp hFloor p hpList)
      exact far_nine_prime_eleven_not_dvd p hpList (e / 2) htPrime htLo (by omega)
        (hOrder p hpU hpFloor) (by simpa only [Nat.add_comm] using hRaw p hpU)
    have hBound := weight_le_of_disjoint_prefix hAS hUS hSep hCard hA hUWeight hSmall
    rw [hACard] at hBound
    exact hBound
  refine ⟨?_, hFar⟩
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    obtain ⟨A, hAS, hACard, hCat⟩ := core45_near_six_small_exteriors_catalog h hS hm4 he4 hb hCore hc hcD
    change A ⊆ S at hAS
    have hMem (p : ℕ) (hp : p ∈ A) : p = c ∨ p ∈ beforeSixthList b c := by
      simpa only [beforeSixthTable, List.mem_toFinset] using hCat p hp
    have hA := near_six_large_prefix_binary_weight_le hb hc hACard.le hMem
    have hSep : Disjoint A U := Finset.disjoint_left.mpr fun p hpA hpU => by
      have hpFloor := near_five_catalog_gt_122 hb hc (hCat p hpA)
      exact near_five_catalog_eleven_not_dvd hb hc (hCat p hpA) htPrime htLo (by omega)
        (hOrder p hpU hpFloor) (hRaw p hpU)
    have hBound := weight_le_of_disjoint_prefix hAS hUS hSep hCard hA hUWeight hSmall
    rw [hACard] at hBound
    exact hBound
  · exact (hFar (fun c hc hcD => hClose ⟨c, hc, hcD⟩)).trans (by decide)

#print axioms core45_six_large_eleven_prefix_weight_budget

end OMA.Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget
