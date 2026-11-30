import Erdos1052Z11TwoLargeSeedExteriors
import Erdos1052Z11HigherBinaryHalfIndices
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoLargeSeedExteriorsAtSixteen

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NearPrefixSeedExclusions (core45_three_seed_free_prefix)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11LargeQuotientFactors (two_large_quotient_prime_factors)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private binary_quotient_mono eleven_quotient_mono from Erdos1052Z11TwoLargeSeedExteriors

set_option exponentiation.threshold 5006 in
/-- Each normalized seed contributes a distinct large exterior prime in the
sixteen-prime window of either 45-prime core. -/
theorem core45_two_large_seed_exteriors_at_sixteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Y := (1 + 11 ^ n.factorization 11) / 122
    T.card ≤ 16 → ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ p ∣ X ∧ q ∣ Y ∧
      10 ^ 52 < p ∧ 10 ^ 32 < q := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 16 → ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ p ∣ X ∧ q ∣ Y ∧ 10 ^ 52 < p ∧ 10 ^ 32 < q
  intro hCount
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hm : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hDvd : X * Y ∣ ∏ p ∈ T, p :=
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hBinary : ((10 : ℕ) ^ 52) ^ 16 < X :=
    (by decide +kernel : ((10 : ℕ) ^ 52) ^ 16 < (2 ^ 5006 + 1) / 5).trans_le
      (binary_quotient_mono hm)
  by_cases he838 : 838 ≤ e
  · exact two_large_quotient_prime_factors (K := 15) (L := 10 ^ 52) (R := 10 ^ 32)
      hT hCount (by decide) (by decide) hDvd hBinary
      ((by decide +kernel : ((10 : ℕ) ^ 32) ^ 15 < (1 + 11 ^ 838) / 122).trans_le
        (eleven_quotient_mono he838))
  obtain ⟨U, hU, hUCard, hNo⟩ :=
    core45_three_seed_free_prefix h hS hm4 he4 hb hCore (lt_of_not_ge he838)
  have hX : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have h122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hY : Y ∣ 1 + 11 ^ e := Nat.div_dvd_of_dvd h122
  have hCoprime : (X * Y).Coprime (∏ p ∈ U, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    refine ((hT p (hU hp)).coprime_iff_not_dvd.mpr ?_).symm
    intro hpDvd
    rcases (hT p (hU hp)).dvd_mul.mp hpDvd with hpX | hpY
    · exact (hNo p hp).1 (hpX.trans hX)
    · exact (hNo p hp).2 (hpY.trans hY)
  have hProd : (∏ p ∈ T, p) = (∏ p ∈ U, p) * (∏ p ∈ T \ U, p) :=
    (Finset.prod_sdiff (f := fun p => p) hU).symm.trans (mul_comm _ _)
  have hTail : X * Y ∣ ∏ p ∈ T \ U, p := hCoprime.dvd_of_dvd_mul_left (hProd ▸ hDvd)
  have hCard : (T \ U).card ≤ 13 := by
    rw [Finset.card_sdiff_of_subset (s := U) (t := T) hU, hUCard]
    exact Nat.sub_le_sub_right hCount 3
  have hBinary13 : ((10 : ℕ) ^ 52) ^ 13 < X :=
    (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ) ^ 52) (by decide : 13 ≤ 16)).trans_lt hBinary
  obtain ⟨p, hp, q, hq, hNe, hpX, hqY, hpLarge, hqLarge⟩ :=
    two_large_quotient_prime_factors (T := T \ U) (K := 12) (L := 10 ^ 52) (R := 10 ^ 32)
      (fun r hr => hT r (Finset.mem_sdiff.mp hr).1) hCard (by decide) (by decide) hTail hBinary13
      ((by decide +kernel : ((10 : ℕ) ^ 32) ^ 12 < (1 + 11 ^ 382) / 122).trans_le
        (eleven_quotient_mono he382))
  exact ⟨p, (Finset.mem_sdiff.mp hp).1, q, (Finset.mem_sdiff.mp hq).1, hNe, hpX, hqY,
    hpLarge, hqLarge⟩

end OMA.Erdos1052Z11TwoLargeSeedExteriorsAtSixteen
