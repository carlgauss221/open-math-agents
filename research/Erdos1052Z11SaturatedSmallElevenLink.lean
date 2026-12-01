import Erdos1052Z11NearFourPairSmallLinkShapes
import Erdos1052Z11PrimeElevenSeedOrder
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SaturatedSmallElevenLink

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 closePrimes floor_and_cases_of_balance)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearFourPairSmallLinkShapes (core45_saturated_small_seed_link_shapes_and_weight)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private free from Erdos1052Z11Core45FarSieveData
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

/-- A small normalized eleven-seed factor in the saturated tail gives
a linked pair of successor forms and the order congruence for that seed. -/
theorem core45_exists_saturated_small_eleven_link {n b c : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (htPrime : (n.factorization 11 / 2).Prime) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    let R := S \ U
    U ⊆ S → c ∈ U → (∀ p ∈ U, p < 1191 * 10 ^ 27) →
      (∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) →
      K ⊆ R → R.card = 2 * K.card →
      (∀ x ∈ K, ∃ r ∈ R \ K, r ∣ x + 1) →
      (∀ r ∈ R \ K, ∃ x ∈ K, r ∣ x + 1) →
      (S.filter (fun p => p ∣ Y)).Nonempty →
      ∃ r x a k j : ℕ, ∃ F H : Finset ℕ, 1 ≤ a ∧
        r + 1 = 2 ^ a * 11 ^ k * (∏ p ∈ F, p) ∧
        x + 1 = 2 * 11 ^ j * r * (∏ p ∈ H, p) ∧
        (∀ p ∈ F, p ∈ free b ∨ p ∈ closePrimes ∨ (p ∈ nearNinePrimeList ∧ p < 1191 * 10 ^ 27)) ∧
        (∀ p ∈ H, p ∈ free b ∨ p ∈ closePrimes ∨ (p ∈ nearNinePrimeList ∧ p < 1191 * 10 ^ 27)) ∧
        58922351164924629223 ≤ r ∧ r + 1 ≤ (10 ^ 45 + 1) / 2 + 1 ∧ x + 1 ≤ 10 ^ 45 + 1 ∧
        4 * (e / 2) ∣ x - 1 ∧ x ∣ 1 + 11 ^ e := by
  intro P T S m e X Y K R hUS hcU hUHi hUCat hKR hSat hSupply hCoverage hYSmall
  obtain ⟨x, hxY⟩ := hYSmall
  obtain ⟨hxS, hxDiv⟩ := Finset.mem_filter.mp hxY
  have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxS, Or.inr hxDiv⟩
  obtain ⟨r, hr, hrDiv⟩ := hSupply x hxK
  have hSupplyR (p : ℕ) (hp : p ∈ K) : ∃ r ∈ R, r ∣ p + 1 := by
    obtain ⟨d, hd, hpDvd⟩ := hSupply p hp
    exact ⟨d, (Finset.mem_sdiff.mp hd).1, hpDvd⟩
  obtain ⟨a, k, j, F, H, haEq, hrEq, hxEq, hF, hH, hrLo, hrHi, hxHi⟩ :=
    core45_saturated_small_seed_link_shapes_and_weight h hS hm4 he4 hb hCore hc hcD
      hUS hcU hUHi hUCat hKR hSat hSupplyR hCoverage hr hxK hrDiv
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hrS : r ∈ S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).1
  have hrP := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hrS).1).1
  obtain ⟨hrPrime, hrTwo⟩ := hP r hrP
  have hrOdd := Nat.odd_iff.mp (hrPrime.odd_of_ne_two hrTwo)
  have hrTwoDvd : (2 : ℕ) ^ 1 ∣ r + 1 := by rw [pow_one]; omega
  have hrW : 1 ≤ padicValNat 2 (r + 1) :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) (Nat.succ_ne_zero r)).mp hrTwoDvd
  have ha : 1 ≤ a := haEq ▸ hrW
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hxS).1
  have hxPrime := (hP x hxP).1
  have hxFloor := (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP x hxP hxOut).1
  have hxLo : 61 < x := (by decide : 61 < 25364273089539473407).trans_le hxFloor
  change e % 4 = 2 at he4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hxRaw : x ∣ 1 + 11 ^ e := hxDiv.trans (Nat.div_dvd_of_dvd h122)
  have hOrder : 4 * (e / 2) ∣ x - 1 := by
    apply four_mul_index_dvd_prime_sub_one_of_eleven_seed hxPrime hxLo htPrime
      (Nat.odd_iff.mpr (by omega))
    rwa [show 2 * (e / 2) = e by omega]
  exact ⟨r, x, a, k, j, F, H, ha, hrEq, hxEq, hF, hH, hrLo, hrHi, hxHi, hOrder, hxRaw⟩

#print axioms core45_exists_saturated_small_eleven_link

end OMA.Erdos1052Z11SaturatedSmallElevenLink
