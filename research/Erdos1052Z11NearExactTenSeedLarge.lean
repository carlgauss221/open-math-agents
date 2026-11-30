import Erdos1052Z11TwoSeedResidues
import Erdos1052Z11TwelveSeedCancellation
import Erdos1052Z11NearExteriorGapData
import Erdos1052Z11OutsideCountLowerBinary
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSeedLarge

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11TwelveSeedResiduals (elevenSeed)
open OMA.Erdos1052Z11TwoSeedResidues (prefix_gcd_dvd_of_cover)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_twopow_dvd)
open OMA.Erdos1052Z11OutsideCountLowerBinary (binary_ge_core_add_card)
open private coprime_seeds_of_not_one_mod_four from Erdos1052Z11TwelveSeedCancellation

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2048

private def nearSeedGcdCap (b c : ℕ) : ℕ :=
  (∏ p ∈ (insert c (coreWith2179742219647188991 b)).filter (fun p => p % 4 = 1), p) *
    (33 * 10 ^ 27) ^ 6

private theorem prefix_gcd_le {seed b c : ℕ} {D : Finset ℕ}
    (hDPrime : ∀ p ∈ D, p.Prime)
    (hCore : insert c (coreWith2179742219647188991 b) ⊆ D)
    (hCard : (D \ insert c (coreWith2179742219647188991 b)).card ≤ 6)
    (hBound : ∀ p ∈ D \ insert c (coreWith2179742219647188991 b), p < 33 * 10 ^ 27)
    (hOnly : ∀ p ∈ D, p ∣ seed → p % 4 = 1) :
    Nat.gcd seed (∏ p ∈ D, p) ≤ nearSeedGcdCap b c := by
  let C := insert c (coreWith2179742219647188991 b)
  let C₁ := C.filter (fun p => p % 4 = 1)
  let D₁ := D.filter (fun p => p % 4 = 1)
  let R := D₁ \ C₁
  have hC₁ : C₁ ⊆ D₁ := Finset.filter_subset_filter _ hCore
  have hR : R ⊆ D \ C := by
    intro p hp
    obtain ⟨hpD, hpC⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpD', hpMod⟩ := Finset.mem_filter.mp hpD
    exact Finset.mem_sdiff.mpr ⟨hpD', fun hpC' => hpC (Finset.mem_filter.mpr ⟨hpC', hpMod⟩)⟩
  have hRCard : R.card ≤ 6 := (Finset.card_le_card hR).trans hCard
  have hGcdDvd : Nat.gcd seed (∏ p ∈ D, p) ∣ ∏ p ∈ D₁, p :=
    prefix_gcd_dvd_of_cover hDPrime fun p hp hDiv => Finset.mem_filter.mpr ⟨hp, hOnly p hp hDiv⟩
  have hD₁Pos : 0 < ∏ p ∈ D₁, p :=
    Finset.prod_pos fun p hp => (hDPrime p (Finset.mem_filter.mp hp).1).pos
  have hRProd : (∏ p ∈ R, p) ≤ (33 * 10 ^ 27) ^ 6 := by
    calc
      _ ≤ ∏ _p ∈ R, 33 * 10 ^ 27 := by
        apply Finset.prod_le_prod
        · intro p hp
          exact Nat.zero_le p
        · intro p hp
          exact (hBound p (hR hp)).le
      _ = (33 * 10 ^ 27) ^ R.card := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hRCard
  calc
    _ ≤ ∏ p ∈ D₁, p := Nat.le_of_dvd hD₁Pos hGcdDvd
    _ = (∏ p ∈ R, p) * ∏ p ∈ C₁, p :=
      (Finset.prod_sdiff (f := fun p : ℕ => p) hC₁).symm
    _ ≤ (33 * 10 ^ 27) ^ 6 * ∏ p ∈ C₁, p := Nat.mul_le_mul_right _ hRProd
    _ = nearSeedGcdCap b c := by unfold nearSeedGcdCap; exact Nat.mul_comm _ _

private theorem seed_divisor_mod_four {m e p : ℕ} (hPrime : p.Prime) (hTwo : p ≠ 2)
    (hmEven : m % 2 = 0) (heEven : e % 2 = 0)
    (hDvd : p ∣ 2 ^ m + 1 ∨ p ∣ elevenSeed e) : p % 4 = 1 := by
  by_contra hMod
  have hCoprime := coprime_seeds_of_not_one_mod_four hPrime hTwo hMod hmEven heEven
  have hNo := hPrime.coprime_iff_not_dvd.mp hCoprime.symm
  rcases hDvd with hBinary | hEleven
  · exact hNo (dvd_mul_of_dvd_left hBinary _)
  · exact hNo (dvd_mul_of_dvd_right hEleven _)

private theorem gcd_cap_checks : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    (10 ^ 123 + 1) * nearSeedGcdCap b c ≤ 2 ^ 1114 + 1 ∧
      (10 ^ 78 + 1) * nearSeedGcdCap b c ≤ elevenSeed 282 := by
  decide +kernel

private theorem lt_div_gcd_of_cap {seed prefixProduct bound cap : ℕ}
    (hPositive : 0 < seed) (hGcd : Nat.gcd seed prefixProduct ≤ cap)
    (hCross : (bound + 1) * cap ≤ seed) :
    bound < seed / Nat.gcd seed prefixProduct := by
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left _ hPositive)).mpr
  exact (Nat.mul_le_mul_left (bound + 1) hGcd).trans hCross

/-- A large binary exponent leaves a residue exceeding the cube bound. -/
theorem binary_seed_residue_gt_of_large_m {m b c : ℕ} {D : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hDPrime : ∀ p ∈ D, p.Prime ∧ p ≠ 2)
    (hCore : insert c (coreWith2179742219647188991 b) ⊆ D)
    (hCard : (D \ insert c (coreWith2179742219647188991 b)).card ≤ 6)
    (hBound : ∀ p ∈ D \ insert c (coreWith2179742219647188991 b), p < 33 * 10 ^ 27)
    (hm4 : m % 4 = 2) (hmLarge : 1114 ≤ m) :
    10 ^ 123 < (2 ^ m + 1) / Nat.gcd (2 ^ m + 1) (∏ p ∈ D, p) := by
  have hOnly (p : ℕ) (hp : p ∈ D) (hd : p ∣ 2 ^ m + 1) : p % 4 = 1 :=
    seed_divisor_mod_four (e := 0) (hDPrime p hp).1 (hDPrime p hp).2
      (by omega) (by decide) (.inl hd)
  have hG := prefix_gcd_le (fun p hp => (hDPrime p hp).1) hCore hCard hBound hOnly
  have hMono : (2 ^ 1114 + 1 : ℕ) ≤ 2 ^ m + 1 :=
    Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hmLarge) 1
  exact lt_div_gcd_of_cap (by positivity) hG ((gcd_cap_checks b hb c hc).1.trans hMono)

/-- A large eleven exponent leaves a residue exceeding the square bound. -/
theorem eleven_seed_residue_gt_of_large_e {e b c : ℕ} {D : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hDPrime : ∀ p ∈ D, p.Prime ∧ p ≠ 2)
    (hCore : insert c (coreWith2179742219647188991 b) ⊆ D)
    (hCard : (D \ insert c (coreWith2179742219647188991 b)).card ≤ 6)
    (hBound : ∀ p ∈ D \ insert c (coreWith2179742219647188991 b), p < 33 * 10 ^ 27)
    (he4 : e % 4 = 2) (heLarge : 282 ≤ e) :
    10 ^ 78 < elevenSeed e / Nat.gcd (elevenSeed e) (∏ p ∈ D, p) := by
  have hOnly (p : ℕ) (hp : p ∈ D) (hd : p ∣ elevenSeed e) : p % 4 = 1 :=
    seed_divisor_mod_four (m := 0) (hDPrime p hp).1 (hDPrime p hp).2
      (by decide) (by omega) (.inr hd)
  have hG := prefix_gcd_le (fun p hp => (hDPrime p hp).1) hCore hCard hBound hOnly
  have hMono : elevenSeed 282 ≤ elevenSeed e := by
    unfold elevenSeed
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) heLarge) 1)
  have hPositive : 0 < elevenSeed e := (by decide +kernel : 0 < elevenSeed 282).trans_le hMono
  exact lt_div_gcd_of_cap hPositive hG ((gcd_cap_checks b hb c hc).2.trans hMono)

/-- The enlarged close-prime core and its nine exterior primes force the
binary exponent to be at least 418. -/
theorem binary_exponent_ge_of_nine {m e b c : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCore : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hCard : (P \ insert c (coreWith2179742219647188991 b)).card = 9) : 418 ≤ m := by
  simpa only [hCard] using
    (binary_ge_core_add_card hP E hm4 he4 hCore (near_core_twopow_dvd hb hc))

end OMA.Erdos1052Z11NearExactTenSeedLarge
