import Erdos1052Z11FourExteriorPrimesAfterCore45
import Erdos1052Z11FiniteTailWeightBounds
import Erdos1052Z11TenPrefixRanges
import Erdos1052Z11EightExteriorSixGapSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts core_products_eq)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11FiniteTailWeightBounds (seeded_prefix_tail_ge_two_of_floors)
open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private ratio_weight from Erdos1052Z11EightExteriorSixGapSieve
open private weight_ratio from Erdos1052Z11FifthPrefixGapSieve

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512

/-- The successor product and the prime product after inserting the close prime. -/
def nearProducts (b c : ℕ) : ℕ × ℕ :=
  ((coreProducts b).1 * (c + 1), (coreProducts b).2 * c)

theorem near_products_eq {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    nearProducts b c =
      ((∏ d ∈ insert c (coreWith2179742219647188991 b), (d + 1)),
        ∏ d ∈ insert c (coreWith2179742219647188991 b), d) := by
  simp only [nearProducts, core_products_eq hb,
    Finset.prod_insert (near_core_data hb hc).1, Nat.mul_comm]

/-- A strict cutoff for the least of the three primes outside the enlarged core. -/
def firstCut (b c : ℕ) : ℕ :=
  if b = 57541523965341613 then
    if c = 25364273089539473407 then 318166403889378825845 else 124126813935479366286
  else
    if c = 25364273089539473407 then 318166368079191099783 else 124126808485068959576

/-- Integer comparison for an abundance bound with seed exponents at least 414 and 78. -/
def belowSeededCut (R : ℕ × ℕ) (k L : ℕ) : Prop :=
  (2 ^ 414 + 1) * (11 ^ 78 + 1) * R.1 * (L + 1) ^ k <
    2 * 2 ^ 414 * 11 ^ 78 * R.2 * L ^ k

instance (R : ℕ × ℕ) (k L : ℕ) : Decidable (belowSeededCut R k L) := by
  unfold belowSeededCut
  infer_instance

theorem first_cut_valid {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    belowSeededCut (nearProducts b c) 3 (firstCut b c) ∧
      firstCut b c ≤ 320000000000000000000 := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      belowSeededCut (nearProducts b c) 3 (firstCut b c) ∧
        firstCut b c ≤ 320000000000000000000 := by decide +kernel
  exact hCheck b hb c hc

theorem enlarged_core_le_threshold {b c d : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ insert c (coreWith2179742219647188991 b)) :
    d ≤ lowerThreshold (nearProducts b c) := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      ∀ d ∈ insert c (coreWith2179742219647188991 b), d ≤ lowerThreshold (nearProducts b c) := by
    decide +kernel
  exact hCheck b hb c hc d hd

theorem near_weight_eq {b c : ℕ} {P : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P) :
    let R := nearProducts b c
    (∏ d ∈ insert c (coreWith2179742219647188991 b), W d) = (R.1 : ℚ) / R.2 := by
  dsimp only
  rw [near_products_eq hb hc, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [weight_ratio (hP p (hD hp)).1.pos]

theorem extend_weight_eq {d : ℕ} {D : Finset ℕ} {R : ℕ × ℕ}
    (hd : 0 < d) (hdOut : d ∉ D) (hWeight : ∏ x ∈ D, W x = (R.1 : ℚ) / R.2) :
    let R' := extendProducts R d
    (∏ x ∈ insert d D, W x) = (R'.1 : ℚ) / R'.2 := by
  rw [Finset.prod_insert hdOut, hWeight, mul_comm, ratio_weight hd]
  rfl

private theorem prefix_weight_lt_two {m e : ℕ} {P D : Finset ℕ} (hD : D ⊆ P)
    (hEq : seedRatio m e * (∏ p ∈ P, W p) = 2) : (∏ p ∈ D, W p) < 2 := by
  have hProdPos : (0 : ℚ) < ∏ p ∈ P, W p :=
    Finset.prod_pos fun p _ => zero_lt_one.trans_le (weight_one p)
  have hOne : (1 : ℚ) < seedRatio m e := by
    unfold seedRatio
    have hTwo : (1 : ℚ) < 1 + 1 / (2 : ℚ) ^ m := by linarith [show 0 < (1 : ℚ) / 2^m by positivity]
    have hEleven : (1 : ℚ) ≤ 1 + 1 / (11 : ℚ) ^ e := le_add_of_nonneg_right (by positivity)
    calc
      1 < 1 + 1 / (2 : ℚ) ^ m := hTwo
      _ ≤ (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) := le_mul_of_one_le_right (by positivity) hEleven
  calc
    _ ≤ ∏ p ∈ P, W p := Finset.prod_le_prod_of_subset_of_one_le hD
      (fun p _ => zero_le_one.trans (weight_one p)) (fun p _ _ => weight_one p)
    _ < 2 := by
      rw [← hEq]
      exact lt_mul_of_one_lt_left hProdPos hOne

/-- A prefix with its next prime still has raw weight below two. -/
theorem threshold_lt_of_balance {m e x : ℕ} {P D : Finset ℕ} {R : ℕ × ℕ}
    (hD : D ⊆ P) (hx : x ∈ P \ D) (hxPos : 0 < x) (hB : 0 < R.2)
    (hWeight : ∏ p ∈ D, W p = (R.1 : ℚ) / R.2)
    (hAbundance : seedRatio m e * (∏ p ∈ P, W p) = 2) : lowerThreshold R < x := by
  obtain ⟨hxP, hxD⟩ := Finset.mem_sdiff.mp hx
  have hD' : insert x D ⊆ P := Finset.insert_subset hxP hD
  have hBQ : (0 : ℚ) < R.2 := by exact_mod_cast hB
  have hRaw := prefix_weight_lt_two hD hAbundance
  rw [hWeight, div_lt_iff₀ hBQ] at hRaw
  have hR : R.1 < 2 * R.2 := by exact_mod_cast hRaw
  have hRaw' := prefix_weight_lt_two hD' hAbundance
  rw [extend_weight_eq hxPos hxD hWeight, div_lt_iff₀ (show (0 : ℚ) < (extendProducts R x).2 by
    exact_mod_cast Nat.mul_pos hB hxPos)] at hRaw'
  have hRX : R.1 * (x + 1) < 2 * (R.2 * x) := by exact_mod_cast hRaw'
  unfold lowerThreshold
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hR)).mpr
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at hRX
  have hSplit : x * (2 * R.2 - R.1) + R.1 * x = (2 * R.2) * x := by
    rw [Nat.mul_comm x, ← Nat.add_mul, Nat.sub_add_cancel hR.le]
  omega

private theorem seed_414_78_eq :
    seedRatio 414 78 =
      (((2 ^ 414 + 1) * (11 ^ 78 + 1) : ℕ) : ℚ) / ((2 ^ 414 * 11 ^ 78 : ℕ) : ℚ) := by
  decide +kernel

/-- An integer comparison at a trial cutoff bounds the actual least prime. -/
theorem lt_seeded_cut_of_balance {m e x k L : ℕ} {P D : Finset ℕ} {R : ℕ × ℕ}
    (hm : 414 ≤ m) (he : 78 ≤ e) (hD : D ⊆ P) (hCard : (P \ D).card = k)
    (hMin : ∀ y ∈ P \ D, x ≤ y) (hx : 0 < x) (hL : 0 < L) (hB : 0 < R.2)
    (hWeight : ∏ p ∈ D, W p = (R.1 : ℚ) / R.2)
    (hAbundance : seedRatio m e * (∏ p ∈ P, W p) = 2)
    (hCheck : belowSeededCut R k L) : x < L := by
  by_contra! hLarge
  have hUpper := seeded_prefix_tail_ge_two_of_floors hm he hD hCard hMin hx hAbundance
  rw [hWeight] at hUpper
  have hWX : 0 ≤ W x := zero_le_one.trans (weight_one x)
  have hPow : W x ^ k ≤ W L ^ k := pow_le_pow_left₀ hWX (weight_antitone_of_pos hL hLarge) k
  have hPre : 0 ≤ seedRatio 414 78 * ((R.1 : ℚ) / R.2) := by unfold seedRatio; positivity
  have hBound := hUpper.trans (mul_le_mul_of_nonneg_left hPow hPre)
  apply (not_lt_of_ge hBound)
  rw [seed_414_78_eq, weight_ratio hL, div_pow, div_mul_div_comm, div_mul_div_comm,
    div_lt_iff₀ (by positivity)]
  have hCross : (((2 ^ 414 + 1) * (11 ^ 78 + 1) * R.1 * (L + 1) ^ k : ℕ) : ℚ) <
      ((2 * 2 ^ 414 * 11 ^ 78 * R.2 * L ^ k : ℕ) : ℚ) := by exact_mod_cast hCheck
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] at hCross ⊢
  exact hCross

end OMA.Erdos1052Z11NearFourBounds
