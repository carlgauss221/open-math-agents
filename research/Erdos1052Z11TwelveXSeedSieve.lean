import Erdos1052Z11TwelveXSeedData
import Erdos1052Z11TwelveSeedResiduals
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelveXSeedSieve

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11TwelveXSeedData (twelveExteriorSeedCatalog tenthCoreMultipliers)
open OMA.Erdos1052Z11TwelveSeedResiduals (elevenSeed)
open private free from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

private def shape_avoids_seeds (d j : ℕ) : Prop :=
  let x := 2 * 11 ^ j * d - 1
  58922351164924629223 ≤ x ∧ x < 52 * 10 ^ 28 → ¬ x ∣ elevenSeed 82 ∧ ¬ x ∣ elevenSeed 86

private instance (d j : ℕ) : Decidable (shape_avoids_seeds d j) := by
  unfold shape_avoids_seeds
  infer_instance

private theorem checked_core {b : ℕ} (hb : b ∈ partners) :
    ∀ d ∈ tenthCoreMultipliers b, ∀ j : Fin 29, shape_avoids_seeds d j := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem checked_exterior {b : ℕ} (hb : b ∈ partners) :
    ∀ d ∈ twelveExteriorSeedCatalog b, ∀ j : Fin 10, shape_avoids_seeds d j := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem checked_mixed {b : ℕ} (hb : b ∈ partners) :
    ∀ u ∈ twelveExteriorSeedCatalog b, ∀ c ∈ free b, shape_avoids_seeds (u * c) 0 := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem no_seed_divisor_of_checked_shape {e d j x : ℕ} (hChecked : shape_avoids_seeds d j)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 52 * 10 ^ 28)
    (hEq : x + 1 = 2 * 11 ^ j * d) (he : e = 82 ∨ e = 86) : ¬ x ∣ elevenSeed e := by
  have hxEq : x = 2 * 11 ^ j * d - 1 := by omega
  rw [hxEq] at hxLo hxHi ⊢
  obtain ⟨h82, h86⟩ := hChecked ⟨hxLo, hxHi⟩
  rcases he with rfl | rfl
  · exact h82
  · exact h86

theorem no_seed_divisor_of_core_shape {b e j d x : ℕ} (hb : b ∈ partners)
    (hd : d ∈ tenthCoreMultipliers b) (hj : j < 29)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 52 * 10 ^ 28)
    (hEq : x + 1 = 2 * 11 ^ j * d) (he : e = 82 ∨ e = 86) : ¬ x ∣ elevenSeed e :=
  no_seed_divisor_of_checked_shape (checked_core hb d hd ⟨j, hj⟩) hxLo hxHi hEq he

theorem no_seed_divisor_of_exterior_shape {b e j d x : ℕ} (hb : b ∈ partners)
    (hd : d ∈ twelveExteriorSeedCatalog b) (hj : j < 10)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 52 * 10 ^ 28)
    (hEq : x + 1 = 2 * 11 ^ j * d) (he : e = 82 ∨ e = 86) : ¬ x ∣ elevenSeed e :=
  no_seed_divisor_of_checked_shape (checked_exterior hb d hd ⟨j, hj⟩) hxLo hxHi hEq he

theorem no_seed_divisor_of_mixed_shape {b e u c x : ℕ} (hb : b ∈ partners)
    (hu : u ∈ twelveExteriorSeedCatalog b) (hc : c ∈ free b)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 52 * 10 ^ 28)
    (hEq : x + 1 = 2 * 11 ^ 0 * (u * c)) (he : e = 82 ∨ e = 86) : ¬ x ∣ elevenSeed e :=
  no_seed_divisor_of_checked_shape (checked_mixed hb u hu c hc) hxLo hxHi hEq he

end OMA.Erdos1052Z11TwelveXSeedSieve
