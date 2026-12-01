import Erdos1052Z11NearEighteenSophieSupport
import Erdos1052Z11EarlyBinarySophieComposites
import Erdos1052Z11FourSophieBinaryBlocks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearNormalizedSophieBlocks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenSophieSupport
  (core45_near_binary_factors_prime_of_four_large_nonseeds)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private sophie_product from Erdos1052Z11FourSophieBinaryBlocks

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 3000

/-- The canonical Sophie blocks multiply to the normalized seed and both
exceed the large-exterior cutoff. -/
theorem normalized_sophie_blocks_large_product {s : ℕ} (hsOdd : Odd s) (hsLo : 2503 ≤ s) :
    plusBlock s * minusBlock s = (2 ^ (2 * s) + 1) / 5 ∧
      10 ^ 45 < plusBlock s ∧ 10 ^ 45 < minusBlock s := by
  have hRaw : (2 : ℕ) ^ (2 * s) + 1 = sophieMinus s * sophiePlus s := sophie_product hsOdd
  have hOdd := Nat.odd_iff.mp hsOdd
  have hFive : (5 : ℕ) ∣ sophieMinus s * sophiePlus s :=
    hRaw ▸ five_dvd_binary_seed (m := 2 * s) (by omega)
  have hRad : (2 : ℕ) ^ ((s + 1) / 2) ≤ 2 ^ (s - 1) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hTop : (2 : ℕ) ^ s = 2 ^ (s - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hMinusLo : (2 : ℕ) ^ (s - 1) ≤ sophieMinus s := by
    unfold sophieMinus
    omega
  have hPlusLo : (2 : ℕ) ^ (s - 1) ≤ sophiePlus s := by
    unfold sophiePlus
    have hCenter := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le s 1)
    exact (hCenter.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have hBase : (10 ^ 45 + 1) * 5 ≤ (2 : ℕ) ^ (s - 1) :=
    (by decide +kernel : (10 ^ 45 + 1) * 5 ≤ (2 : ℕ) ^ 2502).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hDivLo {x : ℕ} (hx : (2 : ℕ) ^ (s - 1) ≤ x) : 10 ^ 45 < x / 5 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (5 : ℕ))).mpr (hBase.trans hx)
  have hScaled :
      sophieMinus s * sophiePlus s = 5 * (minusBlock s * plusBlock s) := by
    by_cases hPlusFive : 5 ∣ sophiePlus s
    · rw [minusBlock, plusBlock, if_pos hPlusFive, if_pos hPlusFive,
        show 5 * (sophieMinus s * (sophiePlus s / 5)) =
          sophieMinus s * (5 * (sophiePlus s / 5)) by ac_rfl,
        Nat.mul_div_cancel' hPlusFive]
    · have hMinusFive := ((by decide : Nat.Prime 5).dvd_mul.mp hFive).resolve_right hPlusFive
      rw [minusBlock, plusBlock, if_neg hPlusFive, if_neg hPlusFive,
        ← Nat.mul_assoc, Nat.mul_div_cancel' hMinusFive]
  refine ⟨by rw [Nat.mul_comm (plusBlock s) (minusBlock s), hRaw, hScaled,
    Nat.mul_div_cancel_left _ (by decide : 0 < (5 : ℕ))], ?_, ?_⟩
  · unfold plusBlock
    split
    · exact hDivLo hPlusLo
    · exact (hDivLo hPlusLo).trans_le (Nat.div_le_self _ _)
  · unfold minusBlock
    split
    · exact (hDivLo hMinusLo).trans_le (Nat.div_le_self _ _)
    · exact hDivLo hMinusLo

/-- Under four large nonseeds, the two canonical normalized Sophie blocks
are prime and exceed the large-exterior cutoff. -/
theorem core45_near_normalized_sophie_blocks_prime_of_four_large_nonseeds {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let s := m / 2
    let X := (2 ^ m + 1) / 5
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → N.card = 4 →
      minusBlock s * plusBlock s = X ∧
      (minusBlock s).Prime ∧ (plusBlock s).Prime ∧
      10 ^ 45 < minusBlock s ∧ 10 ^ 45 < plusBlock s := by
  intro P T G m e s X N hCount hN
  change m % 4 = 2 at hm4
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hm : 2 * s = m := by dsimp only [s]; omega
  obtain ⟨hProd, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product hsOdd hsLo
  rw [Nat.mul_comm (plusBlock s) (minusBlock s), hm] at hProd
  have hPrimes :=
    (core45_near_binary_factors_prime_of_four_large_nonseeds h hS hm4 he4 hb hCore hc hcD hCount hN).2
      hProd ((by decide : 1 ≤ (10 : ℕ) ^ 45).trans_lt hMinus)
      ((by decide : 1 ≤ (10 : ℕ) ^ 45).trans_lt hPlus)
  exact ⟨hProd, hPrimes.1, hPrimes.2, hMinus, hPlus⟩

#print axioms normalized_sophie_blocks_large_product
#print axioms core45_near_normalized_sophie_blocks_prime_of_four_large_nonseeds

end OMA.Erdos1052Z11NearNormalizedSophieBlocks
