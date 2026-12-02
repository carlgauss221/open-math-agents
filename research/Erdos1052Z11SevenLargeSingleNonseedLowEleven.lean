import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11FarSevenLargeSmallSeedSupportAtTwenty
import Erdos1052Z11NearSevenLargeSmallSeedWeightAtTwenty

namespace OMA.Erdos1052Z11SevenLargeSingleNonseedLowEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FarSevenLargeSmallSeedSupportAtTwenty (core45_far_seven_large_small_seed_support_at_twenty)
open OMA.Erdos1052Z11NearSevenLargeSmallSeedWeightAtTwenty (core45_near_seven_large_small_seed_weight_at_twenty)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 20000

/-- The eleven supplier of the unique large nonseed is at least the binary
power contributed by that nonseed. The exponent splits off its weight exactly. -/
theorem core45_single_nonseed_eleven_supplier_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 20 → N.card = 1 →
      ∃ r ∈ N, ∃ q ∈ E, r + 1 ≤ q ∧ r ∣ q + 1 ∧
        (∀ p ∈ G, p ∣ q + 1 → p = r) ∧
        m = 379 + (G.card - 1) + (∑ p ∈ S, w p) + w r ∧ 122 * 2 ^ w r ≤ 1 + 11 ^ e := by
  intro P T S G m e E N w hCount hOne
  obtain ⟨r, hrN, q, hqE, hAfter, hLink, hOnly, _⟩ :=
    (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).2 hOne
  change r ∈ N at hrN
  change q ∈ E at hqE
  have hSingle : N = {r} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hrN) (by simp [hOne])).symm
  have hWeight := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hWeight
  rw [hOne, hSingle, Finset.sum_singleton] at hWeight
  have hqY := (Finset.mem_filter.mp hqE).2
  have h122 : 122 ∣ 1 + (11 : ℕ) ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hqScaled : 122 * q ∣ 1 + (11 : ℕ) ^ e := by
    rw [← Nat.mul_div_cancel' h122]
    exact Nat.mul_dvd_mul_left 122 hqY
  have hRawPos : 0 < 1 + (11 : ℕ) ^ e := Nat.add_pos_left Nat.zero_lt_one _
  have hPower : 122 * (2 : ℕ) ^ w r ≤ 1 + 11 ^ e := calc
    _ ≤ 122 * (r + 1) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.succ_pos _) pow_padicValNat_dvd)
    _ ≤ 122 * q := Nat.mul_le_mul_left _ hAfter
    _ ≤ _ := Nat.le_of_dvd hRawPos hqScaled
  exact ⟨r, hrN, q, hqE, hAfter, hLink, hOnly, by omega, hPower⟩

/-- The large supplier gives the binary weight identity for seven large exteriors. -/
theorem core45_seven_large_single_nonseed_eleven_supplier_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 7 → N.card = 1 →
      ∃ r ∈ N, ∃ q ∈ E, r + 1 ≤ q ∧ r ∣ q + 1 ∧
        (∀ p ∈ G, p ∣ q + 1 → p = r) ∧
        m = 385 + (∑ p ∈ S, w p) + w r ∧ 122 * 2 ^ w r ≤ 1 + 11 ^ e := by
  intro P T S G m e E N w hCount hG hOne
  obtain ⟨r, hrN, q, hqE, hAfter, hLink, hOnly, hWeight, hPower⟩ :=
    core45_single_nonseed_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount hOne
  change m = 379 + (G.card - 1) + (∑ p ∈ S, w p) + w r at hWeight
  rw [hG] at hWeight
  exact ⟨r, hrN, q, hqE, hAfter, hLink, hOnly, hWeight, hPower⟩

/-- In the two profiles the supplier forces a lower bound on the eleven seed
in terms of the binary exponent. -/
theorem core45_seven_large_single_nonseed_eleven_power_bounds_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 7 → N.card = 1 →
      122 * 2 ^ (m - 1639) ≤ 1 + 11 ^ e ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → 122 * 2 ^ (m - 1509) ≤ 1 + 11 ^ e) := by
  intro P T G m e N hCount hG hOne
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨r, _, _, _, _, _, _, hSplit, hSeed⟩ :=
    core45_seven_large_single_nonseed_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount hG hOne
  change m = 385 + (∑ p ∈ S, w p) + w r at hSplit
  change 122 * (2 : ℕ) ^ w r ≤ 1 + 11 ^ e at hSeed
  have hCouple (cap : ℕ) (hCap : (∑ p ∈ S, w p) ≤ cap) :
      122 * 2 ^ (m - (385 + cap)) ≤ 1 + 11 ^ e :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (show m - (385 + cap) ≤ w r by omega))).trans hSeed
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : 122 * 2 ^ (m - 1509) ≤ 1 + 11 ^ e := by
    have hWeight := (core45_far_seven_large_small_seed_support_at_twenty
      h hS hm4 he4 hb hCore hAbsent hCount hG).2.2.1
    have hCap : (∑ p ∈ S, w p) ≤ 1124 := (Nat.le_add_right _ _).trans hWeight
    exact hCouple 1124 hCap
  refine ⟨?_, hFar⟩
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    have hWeight := core45_near_seven_large_small_seed_weight_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG
    have hCap : (∑ p ∈ S, w p) ≤ 1254 := (Nat.le_add_right _ _).trans hWeight
    exact hCouple 1254 hCap
  · have hExp : m - 1639 ≤ m - 1509 := by omega
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hExp)).trans
      (hFar fun c hc hcD => hNear ⟨c, hc, hcD⟩)

private theorem binary_lt_of_eleven_power_bound {m e offset eCap cut : ℕ}
    (heHi : e ≤ eCap) (hPower : 122 * (2 : ℕ) ^ (m - offset) ≤ 1 + 11 ^ e)
    (hNumeric : 1 + (11 : ℕ) ^ eCap < 122 * (2 : ℕ) ^ (cut - offset)) : m < cut := by
  by_contra! hToo
  have hBin : 122 * (2 : ℕ) ^ (cut - offset) ≤ 122 * (2 : ℕ) ^ (m - offset) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hToo offset))
  have hEleven : 1 + (11 : ℕ) ^ e ≤ 1 + 11 ^ eCap :=
    Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) heHi) 1
  exact hNumeric.not_ge (hBin.trans (hPower.trans hEleven))

/-- With one large nonseed, a low eleven exponent cuts the binary exponent
below the thresholds used when both powers are beyond the first four ranks. -/
theorem core45_seven_large_single_nonseed_binary_caps_at_low_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 7 → N.card = 1 →
      (e < 4634 → m ≤ 17646) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → e < 4590 → m ≤ 17366) := by
  intro P T G m e N hCount hG hOne
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hPower, hFar⟩ := core45_seven_large_single_nonseed_eleven_power_bounds_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne
  refine ⟨?_, ?_⟩
  · intro he
    have hmLt : m < 17650 := binary_lt_of_eleven_power_bound (eCap := 4630)
      (by omega) hPower (by decide +kernel)
    omega
  · intro hAbsent he
    have hmLt : m < 17370 := binary_lt_of_eleven_power_bound (eCap := 4586)
      (by omega) (hFar hAbsent) (by decide +kernel)
    omega

#print axioms core45_single_nonseed_eleven_supplier_at_twenty
#print axioms core45_seven_large_single_nonseed_eleven_supplier_at_twenty
#print axioms core45_seven_large_single_nonseed_eleven_power_bounds_at_twenty
#print axioms core45_seven_large_single_nonseed_binary_caps_at_low_eleven

end OMA.Erdos1052Z11SevenLargeSingleNonseedLowEleven
