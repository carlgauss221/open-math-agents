import Erdos1052Z11SevenLargeSingleNonseedLowEleven
import Erdos1052Z11SevenLargeTwoNonseedsLowEleven
import Erdos1052Z11SevenLargeThreeNonseedsLowEleven

namespace OMA.Erdos1052Z11AtMostThreeNonseedLowElevenBinaryBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
  (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11SevenLargeSingleNonseedLowEleven
  (core45_single_nonseed_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11SevenLargeTwoNonseedsLowEleven
  (core45_two_nonseed_suffix_weight_le_of_eleven_seed_bound)
open OMA.Erdos1052Z11SevenLargeThreeNonseedsLowEleven
  (core45_three_nonseed_weight_le_of_eleven_seed_bound)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000

/-- When the eleven seed is small, the total binary weight of one to three
large nonseeds gives a bound on the binary exponent. -/
theorem core45_binary_le_of_at_most_three_nonseeds_and_low_eleven {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card ≤ 10 → 1 ≤ N.card → N.card ≤ 3 →
    (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1060 → e < 28818 → m ≤ 202258 := by
  intro P T S G m e N hCount hG hNLo hNHi hW heLo
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change (∑ p ∈ S, w p) ≤ 1060 at hW
  have heHi : e ≤ 28814 := by omega
  have hRaw : 1 + (11 : ℕ) ^ e < 122 * 2 ^ 99674 := calc
    _ ≤ 1 + 11 ^ 28814 := Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) heHi) 1
    _ < _ := by decide +kernel
  have hY : (1 + (11 : ℕ) ^ e) / 122 < 2 ^ (99673 + 1) :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [mul_comm] using hRaw)
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hSplit
  have hBudget : m ≤ 1448 + ∑ p ∈ N, w p := by omega
  rcases (show N.card = 1 ∨ N.card = 2 ∨ N.card = 3 by omega) with hOne | hTwo | hThree
  · obtain ⟨r, _, q, _, _, _, _, hWeight, hPower⟩ :=
      core45_single_nonseed_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount hOne
    change m = 379 + (G.card - 1) + (∑ p ∈ S, w p) + w r at hWeight
    change 122 * (2 : ℕ) ^ w r ≤ 1 + 11 ^ e at hPower
    have hr : w r ≤ 99673 := by
      by_contra! hr
      exact hRaw.not_ge ((Nat.mul_le_mul_left 122
        (Nat.pow_le_pow_right Nat.zero_lt_two hr)).trans hPower)
    omega
  · have hWeights := core45_two_nonseed_suffix_weight_le_of_eleven_seed_bound (ell := 99673)
      h hS hm4 he4 hb hCore N (fun _ hp => hp) hTwo (fun _ _ _ hq _ => hq) hY
    change (∑ p ∈ N, w p) ≤ max (m / 2 + 9) (m / 4 + 5 + 99673) at hWeights
    rcases le_total (m / 2 + 9) (m / 4 + 5 + 99673) with hLe | hLe
    · rw [max_eq_right hLe] at hWeights
      omega
    · rw [max_eq_left hLe] at hWeights
      omega
  · have hWeights := core45_three_nonseed_weight_le_of_eleven_seed_bound (ell := 99673)
      h hS hm4 he4 hb hCore hThree hY
    change (∑ p ∈ N, w p) ≤ max (m / 2 + 9 + 99673) (m / 2 + m / 4 + 14) at hWeights
    rcases le_total (m / 2 + 9 + 99673) (m / 2 + m / 4 + 14) with hLe | hLe
    · rw [max_eq_right hLe] at hWeights
      omega
    · rw [max_eq_left hLe] at hWeights
      omega

#print axioms core45_binary_le_of_at_most_three_nonseeds_and_low_eleven

end OMA.Erdos1052Z11AtMostThreeNonseedLowElevenBinaryBound
