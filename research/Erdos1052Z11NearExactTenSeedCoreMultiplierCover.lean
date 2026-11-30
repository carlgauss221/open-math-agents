import Erdos1052Z11NearExactTenSeedCoreMultiplierData
import Erdos1052Z11NearMinimumSupport

namespace OMA.Erdos1052Z11NearExactTenSeedCore

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem checked_singletons : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    1 ∈ seedCoreMultiplierList b c ∧ ∀ d ∈ availableFactors b c, 2 * d ≤ coreUpper →
      d ∈ seedCoreMultiplierList b c := by
  decide +kernel

private theorem checked_pairs : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    ∀ u ∈ availableFactors b c, ∀ v ∈ availableFactors b c,
      2 * (u * v) ≤ coreUpper → u ≠ v → u * v ∈ seedCoreMultiplierList b c := by
  decide +kernel

private def smallFactors (b c : ℕ) : Finset ℕ :=
  (availableFactors b c).filter fun u => u ≤ coreUpper / (2 * (907039141 : ℕ) ^ 2)

private theorem factor_is_small {b c u v w : ℕ} (hu : u ∈ availableFactors b c)
    (hv : 907039141 ≤ v) (hw : 907039141 ≤ w) (hBound : 2 * (u * (v * w)) ≤ coreUpper) :
    u ∈ smallFactors b c := by
  have hLower : (907039141 : ℕ) ^ 2 ≤ v * w := by
    rw [pow_two]
    exact Nat.mul_le_mul hv hw
  refine Finset.mem_filter.mpr ⟨hu, (Nat.le_div_iff_mul_le (by decide +kernel)).mpr ?_⟩
  calc
    u * (2 * (907039141 : ℕ) ^ 2) = 2 * (u * (907039141 : ℕ) ^ 2) := by ring
    _ ≤ 2 * (u * (v * w)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left u hLower)
    _ ≤ coreUpper := hBound

private theorem checked_triples : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    ∀ u ∈ smallFactors b c, ∀ v ∈ smallFactors b c, ∀ w ∈ smallFactors b c,
      2 * (u * (v * w)) ≤ coreUpper → u ≠ v → u ≠ w → v ≠ w →
        u * (v * w) ∈ seedCoreMultiplierList b c := by
  decide +kernel

/-- Every admissible small product occurs in the raw multiplier list. -/
theorem seed_core_multiplier_mem {b c : ℕ} {F : Finset ℕ} (hb : b ∈ partners)
    (hc : c ∈ closePrimes) (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 3)
    (hBound : 2 * (∏ d ∈ F, d) ≤ coreUpper) :
    (∏ d ∈ F, d) ∈ seedCoreMultiplierList b c := by
  have hCases : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by omega
  rcases hCases with hZero | hOne | hTwo | hThree
  · rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty]
    exact (checked_singletons b hb c hc).1
  · obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp hOne
    rw [Finset.prod_singleton] at hBound ⊢
    exact (checked_singletons b hb c hc).2 u (hF (by simp)) hBound
  · obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hTwo
    have hu := hF (show u ∈ ({u,v} : Finset ℕ) by simp)
    have hv := hF (show v ∈ ({u,v} : Finset ℕ) by simp)
    have huOut : u ∉ ({v} : Finset ℕ) := by simpa using huv
    rw [Finset.prod_insert huOut, Finset.prod_singleton] at hBound ⊢
    exact checked_pairs b hb c hc u hu v hv hBound huv
  · obtain ⟨u,v,w,huv,huw,hvw,rfl⟩ := Finset.card_eq_three.mp hThree
    have hu := hF (show u ∈ ({u,v,w} : Finset ℕ) by simp)
    have hv := hF (show v ∈ ({u,v,w} : Finset ℕ) by simp)
    have hw := hF (show w ∈ ({u,v,w} : Finset ℕ) by simp)
    have huOut : u ∉ ({v,w} : Finset ℕ) := by simp [huv,huw]
    have hvOut : v ∉ ({w} : Finset ℕ) := by simpa using hvw
    rw [Finset.prod_insert huOut, Finset.prod_insert hvOut, Finset.prod_singleton] at hBound ⊢
    have hFloor := (available_factors_data hb hc).2.2.2.2
    have hU := factor_is_small hu (hFloor v hv) (hFloor w hw) hBound
    have hVBound : 2 * (v * (u * w)) ≤ coreUpper := by
      calc
        _ = 2 * (u * (v * w)) := by ac_rfl
        _ ≤ coreUpper := hBound
    have hWBound : 2 * (w * (u * v)) ≤ coreUpper := by
      calc
        _ = 2 * (u * (v * w)) := by ac_rfl
        _ ≤ coreUpper := hBound
    have hV := factor_is_small hv (hFloor u hu) (hFloor w hw) hVBound
    have hW := factor_is_small hw (hFloor u hu) (hFloor v hv) hWBound
    exact checked_triples b hb c hc u hU v hV w hW hBound huv huw hvw

end OMA.Erdos1052Z11NearExactTenSeedCore
