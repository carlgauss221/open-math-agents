import Erdos1052Z11NearGroupedSixthCoreMultipliers
import Erdos1052Z11NearExactTenSeedFifthTable
import Erdos1052Z11FarFirstNineValuationBounds
import Erdos1052Z11PrimeElevenSeedOrder
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11NearSixthShortSeedExclusions

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList beforeSixthTable)
open OMA.Erdos1052Z11NearGroupedSixthMultiplierData (nearGroupedSixthCoreMultiplierList)
open OMA.Erdos1052Z11NearGroupedSixthCoreMultipliers (near_grouped_sixth_core_multiplier_mem)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open private two_le_successor_coefficient successor_exponent_one from Erdos1052Z11FarFirstNineValuationBounds

set_option maxRecDepth 20000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 8000

/-- Bases and half-indices of the short seeds relevant to the sixth minimum
beyond the close prime. -/
def nearSixthShortSeedIndices : List (ℕ × ℕ) :=
  [(2,2657), (2,2659), (2,2897), (2,2971), (2,3011), (2,3041), (2,3083),
    (11,419), (11,421), (11,449), (11,457)]

private theorem index_data {a k : ℕ} (hIndex : (a, k) ∈ nearSixthShortSeedIndices) :
    (a = 2 ∨ a = 11) ∧ k.Prime ∧ k % 2 = 1 := by
  simp only [nearSixthShortSeedIndices, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hIndex
  rcases hIndex with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals exact ⟨by decide, by norm_num1, by decide⟩


private def orderIndexProduct : ℕ := 62132724686515038004367631216399911

private theorem index_product_eq :
    (nearSixthShortSeedIndices.map Prod.snd).prod = orderIndexProduct := by
  decide +kernel

private theorem index_dvd_product {a k : ℕ} (hIndex : (a, k) ∈ nearSixthShortSeedIndices) :
    k ∣ orderIndexProduct := by
  rw [← index_product_eq]
  exact List.dvd_prod (List.mem_map.mpr ⟨(a, k), hIndex, rfl⟩)

private def indexCheck (u : ℕ) (i : ℕ × ℕ) : Bool :=
  if 4 * i.2 ∣ u - 1 then decide (¬ u ∣ i.1 ^ (2 * i.2) + 1) else true

private def multiplierCheck (j M : ℕ) : Bool :=
  let u := 2 * 11 ^ j * M - 1
  if 58922351164924629223 ≤ u ∧ u < 2 ^ 96 then
    if (u - 1).Coprime orderIndexProduct then true
    else nearSixthShortSeedIndices.all (indexCheck u)
  else true

private def profileCoreCheck (b c : ℕ) : Bool :=
  (List.range 28).all (fun j => (nearGroupedSixthCoreMultiplierList b c).all (multiplierCheck j))

private def profileSourceCheck (b c : ℕ) : Bool :=
  (List.range 9).all (fun j => (beforeSixthList b c).all (multiplierCheck j))

private theorem firstNearCore : profileCoreCheck 57541523965341613 25364273089539473407 = true := by
  decide +kernel

private theorem firstFartherCore : profileCoreCheck 57541523965341613 40509232342592651263 = true := by
  decide +kernel

private theorem secondNearCore : profileCoreCheck 57541523968855453 25364273089539473407 = true := by
  decide +kernel

private theorem secondFartherCore : profileCoreCheck 57541523968855453 40509232342592651263 = true := by
  decide +kernel

private theorem firstNearSource : profileSourceCheck 57541523965341613 25364273089539473407 = true := by
  decide +kernel

private theorem firstFartherSource : profileSourceCheck 57541523965341613 40509232342592651263 = true := by
  decide +kernel

private theorem secondNearSource : profileSourceCheck 57541523968855453 25364273089539473407 = true := by
  decide +kernel

private theorem secondFartherSource : profileSourceCheck 57541523968855453 40509232342592651263 = true := by
  decide +kernel

private theorem profiles_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    profileCoreCheck b c = true ∧ profileSourceCheck b c = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact ⟨firstNearCore, firstNearSource⟩
  · exact ⟨firstFartherCore, firstFartherSource⟩
  · exact ⟨secondNearCore, secondNearSource⟩
  · exact ⟨secondFartherCore, secondFartherSource⟩

private theorem check_excludes_seed {u a k j M : ℕ}
    (hCheck : multiplierCheck j M = true) (hIndex : (a, k) ∈ nearSixthShortSeedIndices)
    (hLo : 58922351164924629223 ≤ u) (hHi : u < 2 ^ 96)
    (hOrder : 4 * k ∣ u - 1) (hEq : u = 2 * 11 ^ j * M - 1) : ¬ u ∣ a ^ (2 * k) + 1 := by
  unfold multiplierCheck at hCheck
  rw [← hEq, if_pos ⟨hLo, hHi⟩] at hCheck
  by_cases hCoprime : (u - 1).Coprime orderIndexProduct
  · have hkDvd : k ∣ u - 1 := (dvd_mul_left k 4).trans hOrder
    have hGcd := Nat.dvd_gcd hkDvd (index_dvd_product hIndex)
    exact ((index_data hIndex).2.1.not_dvd_one (hCoprime.gcd_eq_one ▸ hGcd)).elim
  · rw [if_neg hCoprime] at hCheck
    have hRow := List.all_eq_true.mp hCheck (a, k) hIndex
    change (if 4 * k ∣ u - 1 then decide (¬ u ∣ a ^ (2 * k) + 1) else true) = true at hRow
    rw [if_pos hOrder] at hRow
    exact of_decide_eq_true hRow

/-- A prime in the sixth-minimum window with either catalogued successor
form divides neither short seed at an allowed half-index. -/
theorem near_sixth_short_seed_not_dvd_of_shape {b c u a k : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hIndex : (a, k) ∈ nearSixthShortSeedIndices)
    (huPrime : u.Prime) (huLo : 58922351164924629223 ≤ u) (huHi : u < 2 ^ 96)
    (hShape : (∃ v j : ℕ, ∃ F : Finset ℕ, 1 ≤ v ∧ j ≤ 27 ∧ F ⊆ availableFactors b c ∧
      F.card ≤ 3 ∧ u + 1 = 2 ^ v * 11 ^ j * ∏ d ∈ F, d) ∨
      (∃ v j d : ℕ, 1 ≤ v ∧ j ≤ 8 ∧ d ∈ beforeSixthTable b c ∧
        u + 1 = 2 ^ v * 11 ^ j * d)) :
    ¬ u ∣ a ^ (2 * k) + 1 := by
  intro hDvd
  obtain ⟨hBase, hkPrime, hkOdd⟩ := index_data hIndex
  have hk : Odd k := Nat.odd_iff.mpr hkOdd
  have hOrder : 4 * k ∣ u - 1 := by
    rcases hBase with rfl | rfl
    · exact four_mul_index_dvd_prime_sub_one_of_binary_seed huPrime (by omega) hkPrime hk hDvd
    · exact four_mul_index_dvd_prime_sub_one_of_eleven_seed huPrime (by omega) hkPrime hk
        (by simpa only [Nat.add_comm] using hDvd)
  have hFour : 4 ∣ u - 1 := (dvd_mul_right 4 k).trans hOrder
  have hChecked := profiles_checked hb hc
  rcases hShape with ⟨v, j, F, hv, hj, hF, hCard, hEq⟩ | ⟨v, j, d, hv, hj, hd, hEq⟩
  · have hSucc : u + 1 ≤ (10 : ℕ) ^ 29 :=
      (Nat.succ_le_of_lt huHi).trans (by decide +kernel)
    have hBound : 2 * (∏ d ∈ F, d) ≤ (10 : ℕ) ^ 29 :=
      (Nat.mul_le_mul_right _ (two_le_successor_coefficient hv)).trans (hEq ▸ hSucc)
    have hM := near_grouped_sixth_core_multiplier_mem hb hc hF hCard hBound
    have hvOne := successor_exponent_one (by omega) hv hFour (hEq.trans (Nat.mul_assoc _ _ _))
    rw [hvOne, pow_one] at hEq
    have huEq : u = 2 * 11 ^ j * (∏ d ∈ F, d) - 1 := by omega
    have hJ := List.all_eq_true.mp hChecked.1 j (List.mem_range.mpr (by omega : j < 28))
    exact check_excludes_seed (List.all_eq_true.mp hJ _ hM) hIndex huLo huHi hOrder huEq hDvd
  · have hdList : d ∈ beforeSixthList b c := List.mem_toFinset.mp hd
    have hvOne := successor_exponent_one (by omega) hv hFour (hEq.trans (Nat.mul_assoc _ _ _))
    rw [hvOne, pow_one] at hEq
    have huEq : u = 2 * 11 ^ j * d - 1 := by omega
    have hJ := List.all_eq_true.mp hChecked.2 j (List.mem_range.mpr (by omega : j < 9))
    exact check_excludes_seed (List.all_eq_true.mp hJ _ hdList) hIndex huLo huHi hOrder huEq hDvd

#print axioms near_sixth_short_seed_not_dvd_of_shape

end OMA.Erdos1052Z11NearSixthShortSeedExclusions
