import Erdos1052Z11SmallSeedHeavyLinkOrderAt2362
import Erdos1052Z11SmallExteriorHeavyLinkShapes
import Erdos1052Z11PrimeBinarySeedOrder
import Erdos1052Z11PrimeElevenSeedOrder
import Erdos1052Z11BinaryHalfModEight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SmallSeedHeavyLinkAt2362

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11HighSmallExteriorShape (highSmallCoreMultipliers)
open OMA.Erdos1052Z11HighSmallExteriorCatalog
  (highSmallExteriorRows highSmallExteriorRowCheck small_high_exterior_mem_catalog_of_checks)
open OMA.Erdos1052Z11ShortSeedHeavySuccessorKernel (smallLinkCoreFactors)
open OMA.Erdos1052Z11SmallExteriorHeavyLinkShapes (small_exterior_heavy_link_shapes)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 3000

private theorem link_factor_mem_high {b g : ℕ} (hb : b ∈ partners)
    (hg : g ∈ smallLinkCoreFactors b) : g ∈ highSmallCoreMultipliers := by
  have hbCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
    simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
  have hCheck : (smallLinkCoreFactors b).all highSmallCoreMultipliers.contains = true := by
    rcases hbCases with rfl | rfl <;> decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hCheck g hg)

private theorem binary_index_data {s : ℕ} (hs : s = 2657 ∨ s = 2659) :
    s.Prime ∧ s ∈ smallSeedHalfIndicesAt2362 := by
  rcases hs with rfl | rfl <;> norm_num [smallSeedHalfIndicesAt2362]

theorem core45_small_seed_successor_weight_lt_90_at_2362_of_checks {n b : ℕ}
    (hCheck : highSmallExteriorRows.all highSmallExteriorRowCheck = true)
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let S := (P \ C).filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    e = 2362 → (m / 2 = 2657 ∨ m / 2 = 2659) →
      ∀ x ∈ S, (x ∣ 2 ^ m + 1 ∨ x ∣ 1 + 11 ^ e) →
      ∀ p ∈ S, p ∣ x + 1 → padicValNat 2 (p + 1) < 90 := by
  intro P C S m e he hs x hx hSeed p hp hLink
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hx)
  have hxPrime := (hP x hxP).1
  have hxFloor := (floor_and_cases_of_balance hP E hm4 he4 hb hCP x hxP hxOut).1
  have hxLarge : 61 < x := (by decide : 61 < 25364273089539473407).trans_le hxFloor
  let s := m / 2
  change m % 4 = 2 at hm4
  obtain ⟨t, ht, hOrder⟩ : ∃ t ∈ smallSeedHalfIndicesAt2362, 4 * t ∣ x - 1 := by
    rcases hSeed with hBinary | hEleven
    · have hmEq : 2 * s = m := by dsimp only [s]; omega
      rw [← hmEq] at hBinary
      obtain ⟨hsPrime, hsMem⟩ := binary_index_data hs
      have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
      exact ⟨s, hsMem, four_mul_index_dvd_prime_sub_one_of_binary_seed
        hxPrime (by omega) hsPrime hsOdd hBinary⟩
    · rw [he] at hEleven
      exact ⟨1181, by decide, four_mul_index_dvd_prime_sub_one_of_eleven_seed
        hxPrime hxLarge (by norm_num) (by decide) hEleven⟩
  by_contra! hWeight
  have hxFour : 4 ∣ x - 1 := (dvd_mul_right 4 t).trans hOrder
  obtain ⟨a, k, f, j, g, haLo, haHi, hkHi, hf, hjHi, hg, hpShape, hxShape, hpCap, hxHi⟩ :=
    small_exterior_heavy_link_shapes h hS hm4 he4 hb hCore hx hp hLink hxFour hWeight
  have hpT := Finset.mem_of_mem_filter _ hp
  have hpPrime := (hP p (Finset.mem_sdiff.mp hpT).1).1
  have hpMod := core45_exterior_mod_three h hS hm4 hb hCore p hpT
  have hpMem := (small_high_exterior_mem_catalog_of_checks hCheck hpPrime hpCap hpMod haLo
    (by omega) (by omega) (link_factor_mem_high hb hf) hpShape).1
  exact small_seed_heavy_link_order_excluded_at_2362 hpMem hjHi (link_factor_mem_high hb hg)
    ht hxShape hxHi hOrder

#print axioms core45_small_seed_successor_weight_lt_90_at_2362_of_checks

end OMA.Erdos1052Z11Core45SmallSeedHeavyLinkAt2362
