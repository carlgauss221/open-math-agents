import Erdos1052Z11NearSixPrefixArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEightPrefixArithmetic

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearFourBounds (nearProducts belowSeededCut)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_le seedRatio_nonneg)
open private seed_414_78_eq from Erdos1052Z11NearFourBounds
open private W weight_one from Erdos1052Z11Without240283
open private weight_ratio from Erdos1052Z11FifthPrefixGapSieve
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap

set_option exponentiation.threshold 512

/-- Successive cutoffs for the first six of the seven primes outside the enlarged core. -/
def firstLimit : ℕ := 743 * 10 ^ 18
def secondLimit : ℕ := 133 * 10 ^ 20
def thirdLimit : ℕ := 4 * 10 ^ 23
def fourthLimit : ℕ := 445 * 10 ^ 22
def fifthLimit : ℕ := 94 * 10 ^ 24
def sixthLimit : ℕ := 161 * 10 ^ 26

/-- Compare the abundance at independent lower bounds for the final two primes. -/
def belowSeededTwoCuts (R : ℕ × ℕ) (x z : ℕ) : Prop :=
  (2 ^ 414 + 1) * (11 ^ 78 + 1) * R.1 * (x + 1) * (z + 1) <
    2 * 2 ^ 414 * 11 ^ 78 * R.2 * x * z

instance (R : ℕ × ℕ) (x z : ℕ) : Decidable (belowSeededTwoCuts R x z) := by
  unfold belowSeededTwoCuts
  infer_instance

theorem first_cut_check {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    belowSeededCut (nearProducts b c) 7 firstLimit := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      belowSeededCut (nearProducts b c) 7 firstLimit := by decide +kernel
  exact hCheck b hb c hc

private theorem rational_lt_two_of_int {R : ℕ × ℕ} {x z : ℕ}
    (hB : 0 < R.2) (hx : 0 < x) (hz : 0 < z)
    (hCheck : belowSeededTwoCuts R x z) :
    seedRatio 414 78 * ((R.1 : ℚ) / R.2) * W x * W z < 2 := by
  rw [seed_414_78_eq, weight_ratio hx, weight_ratio hz,
    div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_lt_iff₀ (by positivity)]
  have hCross :
      (((2 ^ 414 + 1) * (11 ^ 78 + 1) * R.1 * (x + 1) * (z + 1) : ℕ) : ℚ) <
      ((2 * 2 ^ 414 * 11 ^ 78 * R.2 * x * z : ℕ) : ℚ) := by exact_mod_cast hCheck
  simp only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at hCross ⊢
  exact hCross

/-- The integer floor for the sixth prime and the binary bound for the last
prime make the two remaining weights too small. -/
theorem no_two_tail_of_checks {m e v z : ℕ} {P D : Finset ℕ} {R : ℕ × ℕ}
    (hm : 414 ≤ m) (he : 78 ≤ e) (hD : D ⊆ P)
    (hTail : P \ D = {v,z}) (hvz : v < z) (hVFloor : lowerThreshold R < v) (hzLarge : 10 ^ 90 ≤ z)
    (hB : 0 < R.2) (hWeight : ∏ p ∈ D, W p = (R.1 : ℚ) / R.2)
    (hAbundance : seedRatio m e * ∏ p ∈ P, W p = 2)
    (hCheck : belowSeededTwoCuts R (lowerThreshold R + 1) (10 ^ 90)) : False := by
  let x := lowerThreshold R + 1
  let Z := (10 : ℕ) ^ 90
  have hx : 0 < x := Nat.succ_pos _
  have hZ : 0 < Z := by decide
  have hv : x ≤ v := Nat.succ_le_of_lt hVFloor
  have hEq : seedRatio m e * ((R.1 : ℚ) / R.2) * W v * W z = 2 := by
    rw [← Finset.prod_sdiff (f := W) hD, hTail,
      Finset.prod_insert (by simpa using hvz.ne), Finset.prod_singleton, hWeight] at hAbundance
    convert hAbundance using 1
    ac_rfl
  have hW (p : ℕ) : 0 ≤ W p := zero_le_one.trans (weight_one p)
  have hCore : 0 ≤ ((R.1 : ℚ) / R.2) := by positivity
  have hPrefix := mul_le_mul_of_nonneg_right (seedRatio_le hm he) hCore
  have hBeforeZ := mul_le_mul hPrefix (weight_antitone_of_pos hx hv) (hW v)
    (mul_nonneg (seedRatio_nonneg _ _) hCore)
  have hAll := mul_le_mul hBeforeZ (weight_antitone_of_pos hZ hzLarge) (hW z)
    (mul_nonneg (mul_nonneg (seedRatio_nonneg _ _) hCore) (hW x))
  rw [hEq] at hAll
  exact (not_lt_of_ge hAll) (rational_lt_two_of_int hB hx hZ hCheck)

end OMA.Erdos1052Z11NearEightPrefixArithmetic
