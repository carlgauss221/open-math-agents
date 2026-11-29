import Erdos1052Z11SingleExteriorGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FiniteTailWeightBounds

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_le seedRatio_nonneg)
open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap

/-- Bound the abundance from above using lower seed exponents and a common
lower bound for the primes outside the given prefix. -/
theorem seeded_prefix_tail_ge_two_of_floors {m e m₀ e₀ k x : ℕ} {P D : Finset ℕ}
    (hm : m₀ ≤ m) (he : e₀ ≤ e) (hD : D ⊆ P) (hCard : (P \ D).card = k)
    (hMin : ∀ y ∈ P \ D, x ≤ y) (hX : 0 < x)
    (hAbundance : seedRatio m e * (∏ p ∈ P, W p) = 2) :
    2 ≤ seedRatio m₀ e₀ * (∏ p ∈ D, W p) * W x ^ k := by
  have hW (y : ℕ) : 0 ≤ W y := zero_le_one.trans (weight_one y)
  have hPrefixNonneg : 0 ≤ ∏ y ∈ D, W y := Finset.prod_nonneg (fun y _ => hW y)
  have hTail : (∏ y ∈ P \ D, W y) ≤ W x ^ k := by
    rw [← hCard, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun y _ => hW y)
      (fun y hy => weight_antitone_of_pos hX (hMin y hy))
  calc
    2 = seedRatio m e * (∏ p ∈ D, W p) * (∏ p ∈ P \ D, W p) := by
      rw [mul_assoc, mul_comm (∏ p ∈ D, W p), Finset.prod_sdiff hD, hAbundance]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) hPrefixNonneg)
      hTail (Finset.prod_nonneg (fun y _ => hW y))
      (mul_nonneg (seedRatio_nonneg _ _) hPrefixNonneg)

/-- Use the standard seed exponent floors for the two far profiles. -/
theorem seeded_prefix_tail_ge_two {m e k x : ℕ} {P D : Finset ℕ}
    (hm : 382 ≤ m) (he : 78 ≤ e) (hD : D ⊆ P) (hCard : (P \ D).card = k)
    (hMin : ∀ y ∈ P \ D, x ≤ y) (hX : 0 < x)
    (hAbundance : seedRatio m e * (∏ p ∈ P, W p) = 2) :
    2 ≤ seedRatio 382 78 * (∏ p ∈ D, W p) * W x ^ k :=
  seeded_prefix_tail_ge_two_of_floors hm he hD hCard hMin hX hAbundance

/-- The successor below this cutoff cannot contain 86 factors of 2. -/
theorem binary_val_add_one_le_85_of_lt {v : ℕ} (hv : v < 50000000000000000000000000) :
    padicValNat 2 (v + 1) ≤ 85 := by
  by_contra! h
  have hPower : (2 : ℕ) ^ 86 ≤ 2 ^ padicValNat 2 (v + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
  have hDvd : (2 : ℕ) ^ padicValNat 2 (v + 1) ∣ v + 1 := pow_padicValNat_dvd
  have hUpper : v + 1 ≤ 50000000000000000000000000 := Nat.succ_le_of_lt hv
  have hBound := hPower.trans ((Nat.le_of_dvd (Nat.succ_pos v) hDvd).trans hUpper)
  exact (by decide : ¬ (2 : ℕ) ^ 86 ≤ 50000000000000000000000000) hBound

end OMA.Erdos1052Z11FiniteTailWeightBounds
