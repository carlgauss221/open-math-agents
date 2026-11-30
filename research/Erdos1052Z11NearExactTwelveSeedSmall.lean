import Erdos1052Z11NearExactTwelveSeedLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveSeedSmall

open scoped BigOperators
open OMA.Erdos1052Z11TwelveSeedResiduals (elevenSeed)
open OMA.Erdos1052Z11TwoSeedResidues (prefix_gcd_dvd_of_cover lt_seed_residue_of_cover)
open private lt_div_gcd_of_cap from Erdos1052Z11NearExactTenSeedLarge

set_option exponentiation.threshold 2048

/-- The possible binary seed factors in the covered prefix. -/
def binaryCoreFactors : Finset ℕ := {5, 61, 1933}

/-- The possible eleven seed factors in the covered prefix. -/
def elevenCoreFactors : Finset ℕ := {61, 1933}

private theorem binary_core_product : (∏ p ∈ binaryCoreFactors, p) = 5 * 61 * 1933 := by
  decide +kernel

private theorem eleven_core_product : (∏ p ∈ elevenCoreFactors, p) = 61 * 1933 := by
  decide +kernel

private theorem eleven_seed_mono {e f : ℕ} (h : e ≤ f) : elevenSeed e ≤ elevenSeed f := by
  unfold elevenSeed
  exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) h) 1)

/-- The binary residue at the candidate covering product exceeds the cube bound. -/
theorem binary_seed_residue_gt_of_small_product {m : ℕ} (hm4 : m % 4 = 2) (hmLo : 422 ≤ m) :
    10 ^ 123 < (2 ^ m + 1) / Nat.gcd (2 ^ m + 1) (5 * 61 * 1933) := by
  by_cases hm : 430 ≤ m
  · have hCap : Nat.gcd (2 ^ m + 1) (5 * 61 * 1933) ≤ 5 * 61 * 1933 :=
      Nat.gcd_le_right _ (by decide)
    have hCross : (10 ^ 123 + 1) * (5 * 61 * 1933) ≤ 2 ^ m + 1 :=
      (by decide +kernel : (10 ^ 123 + 1) * (5 * 61 * 1933) ≤ 2 ^ 430 + 1).trans
        (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hm) 1)
    exact lt_div_gcd_of_cap (Nat.succ_pos _) hCap hCross
  · have hCases : m = 422 ∨ m = 426 := by omega
    rcases hCases with rfl | rfl <;> decide +kernel

/-- The eleven residue at the candidate covering product exceeds the square bound. -/
theorem eleven_seed_residue_gt_of_small_product {e : ℕ} (he4 : e % 4 = 2) (heLo : 78 ≤ e) :
    10 ^ 78 < elevenSeed e / Nat.gcd (elevenSeed e) (61 * 1933) := by
  by_cases he : 82 ≤ e
  · have hSeedPos := (by decide +kernel : 0 < elevenSeed 78).trans_le (eleven_seed_mono heLo)
    have hCap : Nat.gcd (elevenSeed e) (61 * 1933) ≤ 61 * 1933 := Nat.gcd_le_right _ (by decide)
    have hCross : (10 ^ 78 + 1) * (61 * 1933) ≤ elevenSeed e :=
      (by decide +kernel : (10 ^ 78 + 1) * (61 * 1933) ≤ elevenSeed 82).trans (eleven_seed_mono he)
    exact lt_div_gcd_of_cap hSeedPos hCap hCross
  · have he78 : e = 78 := by omega
    subst e
    decide +kernel

theorem binary_seed_residue_gt_of_small_cover {m : ℕ} {D : Finset ℕ}
    (hDPrime : ∀ p ∈ D, p.Prime) (hm4 : m % 4 = 2) (hmLo : 422 ≤ m)
    (hCover : ∀ p ∈ D, p ∣ 2 ^ m + 1 → p ∈ binaryCoreFactors) :
    10 ^ 123 < (2 ^ m + 1) / Nat.gcd (2 ^ m + 1) (∏ p ∈ D, p) := by
  have hDvd := prefix_gcd_dvd_of_cover hDPrime hCover
  apply lt_seed_residue_of_cover (Nat.succ_pos _) hDvd
  rw [binary_core_product]
  exact binary_seed_residue_gt_of_small_product hm4 hmLo

theorem eleven_seed_residue_gt_of_small_cover {e : ℕ} {D : Finset ℕ}
    (hDPrime : ∀ p ∈ D, p.Prime) (he4 : e % 4 = 2) (heLo : 78 ≤ e)
    (hCover : ∀ p ∈ D, p ∣ elevenSeed e → p ∈ elevenCoreFactors) :
    10 ^ 78 < elevenSeed e / Nat.gcd (elevenSeed e) (∏ p ∈ D, p) := by
  have hDvd := prefix_gcd_dvd_of_cover hDPrime hCover
  have hSeedPos := (by decide +kernel : 0 < elevenSeed 78).trans_le (eleven_seed_mono heLo)
  apply lt_seed_residue_of_cover hSeedPos hDvd
  rw [eleven_core_product]
  exact eleven_seed_residue_gt_of_small_product he4 heLo

end OMA.Erdos1052Z11NearExactTwelveSeedSmall
