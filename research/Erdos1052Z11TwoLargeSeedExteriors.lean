import Erdos1052Z11NearPrefixSeedExclusions
import Erdos1052Z11LargeQuotientFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoLargeSeedExteriors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NearPrefixSeedExclusions (core45_three_seed_free_prefix)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45BinaryHalfPrimeDivisors
  (core45_binary_2426_and_half_prime_or_ge_2942738)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11LargeQuotientFactors (two_large_quotient_prime_factors)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

private theorem binary_quotient_mono {a b : ℕ} (h : a ≤ b) :
    (2 ^ a + 1) / 5 ≤ (2 ^ b + 1) / 5 :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) h) 1)

private theorem eleven_quotient_mono {a b : ℕ} (h : a ≤ b) :
    (1 + 11 ^ a) / 122 ≤ (1 + 11 ^ b) / 122 :=
  Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) h) 1)

set_option exponentiation.threshold 2500 in
private theorem seed_growth_checks :
    (10 ^ 52 : ℕ) ^ 14 < (2 ^ 2426 + 1) / 5 ∧
    (10 ^ 66 : ℕ) ^ 11 < (2 ^ 2426 + 1) / 5 ∧
    (10 ^ 39 : ℕ) ^ 10 < (1 + 11 ^ 382) / 122 ∧
    (10 ^ 66 : ℕ) ^ 13 < (1 + 11 ^ 838) / 122 := by
  decide +kernel

/-- Each seed contributes a distinct large exterior prime in the
fourteen-prime window of either original core. -/
theorem core45_two_large_seed_exteriors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 14 → ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧
      p ∣ (2 ^ m + 1) / 5 ∧ q ∣ (1 + 11 ^ e) / 122 ∧
      10 ^ 52 < p ∧ 10 ^ 39 < q ∧
      (e < 838 → 10 ^ 66 < p) ∧ (838 ≤ e → 10 ^ 66 < q) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 14 → ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ p ∣ X ∧ q ∣ Y ∧
    10 ^ 52 < p ∧ 10 ^ 39 < q ∧ (e < 838 → 10 ^ 66 < p) ∧ (838 ≤ e → 10 ^ 66 < q)
  intro hCount
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hm : 2426 ≤ m :=
    (core45_binary_2426_and_half_prime_or_ge_2942738 h hS hm4 he4 hb hCore).1
  have hD : X * Y ∣ ∏ p ∈ T, p :=
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  by_cases he838 : 838 ≤ e
  · obtain ⟨p, hp, q, hq, hNe, hpX, hqY, hpLarge, hqLarge⟩ :=
      two_large_quotient_prime_factors (K := 13) (L := 10 ^ 52) (R := 10 ^ 66)
        hT hCount (by decide) (by decide) hD
        (seed_growth_checks.1.trans_le (binary_quotient_mono hm))
        (seed_growth_checks.2.2.2.trans_le (eleven_quotient_mono he838))
    exact ⟨p,hp,q,hq,hNe,hpX,hqY,hpLarge,(by decide : 10 ^ 39 ≤ (10 ^ 66 : ℕ)).trans_lt hqLarge,
      fun hLt => (hLt.not_ge he838).elim, fun _ => hqLarge⟩
  obtain ⟨U, hU, hCardU, hNo⟩ :=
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
    have hPrime := hT p (hU hp)
    have hNot : ¬ p ∣ X * Y := by
      intro hd
      rcases hPrime.dvd_mul.mp hd with hpX | hpY
      · exact (hNo p hp).1 (hpX.trans hX)
      · exact (hNo p hp).2 (hpY.trans hY)
    exact (hPrime.coprime_iff_not_dvd.mpr hNot).symm
  have hProd : (∏ p ∈ T, p) = (∏ p ∈ U, p) * (∏ p ∈ T \ U, p) :=
    (Finset.prod_sdiff (f := fun p => p) hU).symm.trans (mul_comm _ _)
  have hTail : X * Y ∣ ∏ p ∈ T \ U, p := hCoprime.dvd_of_dvd_mul_left (hProd ▸ hD)
  have hCard : (T \ U).card ≤ 11 := by
    rw [Finset.card_sdiff_of_subset (s := U) (t := T) hU, hCardU]
    exact Nat.sub_le_sub_right hCount 3
  obtain ⟨p, hp, q, hq, hNe, hpX, hqY, hpLarge, hqLarge⟩ :=
    two_large_quotient_prime_factors (T := T \ U) (K := 10) (L := 10 ^ 66) (R := 10 ^ 39)
      (fun r hr => hT r (Finset.mem_sdiff.mp hr).1) hCard
      (by decide) (by decide) hTail
      (seed_growth_checks.2.1.trans_le (binary_quotient_mono hm))
      (seed_growth_checks.2.2.1.trans_le (eleven_quotient_mono he382))
  exact ⟨p,(Finset.mem_sdiff.mp hp).1,q,(Finset.mem_sdiff.mp hq).1,hNe,hpX,hqY,
    (by decide : 10 ^ 52 ≤ (10 ^ 66 : ℕ)).trans_lt hpLarge,hqLarge,
    fun _ => hpLarge, fun hGe => (he838 hGe).elim⟩

end OMA.Erdos1052Z11TwoLargeSeedExteriors
