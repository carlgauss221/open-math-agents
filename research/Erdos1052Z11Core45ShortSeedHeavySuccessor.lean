import Erdos1052Z11ShortSeedHeavySuccessorChecks
import Erdos1052Z11Core45NearShortElevenTwelvePairs
import Erdos1052Z11SmallExteriorHeavyLinkShapes
import Erdos1052Z11PrimeElevenSeedOrder
import Erdos1052Z11PrimeBinarySeedOrder
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45ShortSeedHeavySuccessor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11ShortSeedHeavySuccessorKernel
  (shortSeedIndices smallLinkCoreFactors small_seed_successor_check_of_weight not_dvd_of_small_seed_successor_check)
open OMA.Erdos1052Z11Core45NearShortElevenTwelvePairs (nearShortElevenTwelvePairs)
open OMA.Erdos1052Z11SmallExteriorHeavyLinkShapes (small_exterior_heavy_link_shapes)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free freeList free_data free_lower from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 512

/-- In the close short-eleven window, a small seed factor supplies no
small exterior with binary successor weight at least ninety. -/
theorem core45_short_eleven_small_seed_successor_weight_lt_90 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let S := (P \ C).filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    (e, m / 2) ∈ nearShortElevenTwelvePairs →
      ∀ x ∈ S, (x ∣ 2 ^ m + 1 ∨ x ∣ 1 + 11 ^ e) →
      ∀ r ∈ S, r ∣ x + 1 → padicValNat 2 (r + 1) < 90 := by
  intro P C S m e hGrid x hx hSeed r hr hLink
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hx)
  have hxPrime := (hP x hxP).1
  have hxFloor := (floor_and_cases_of_balance hP E hm4 he4 hb hCP x hxP hxOut).1
  have hxBound : 122 < x := (by decide : 122 < 25364273089539473407).trans_le hxFloor
  let s := m / 2
  let t := e / 2
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hRow (e' s' : ℕ) (hPair : (e', s') ∈ nearShortElevenTwelvePairs) :
      s'.Prime ∧ (2, s') ∈ shortSeedIndices ∧
        (e' / 2).Prime ∧ (11, e' / 2) ∈ shortSeedIndices := by
    simp only [nearShortElevenTwelvePairs, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hPair
    rcases hPair with hPair | hPair | hPair | hPair | hPair | hPair |
      hPair | hPair | hPair | hPair | hPair | hPair
    all_goals obtain ⟨rfl, rfl⟩ := hPair
    all_goals norm_num [shortSeedIndices]
  obtain ⟨hsPrime, hsMem, htPrime, htMem⟩ :
      s.Prime ∧ (2, s) ∈ shortSeedIndices ∧ t.Prime ∧ (11, t) ∈ shortSeedIndices :=
    hRow e s hGrid
  obtain ⟨base, index, hIdx, hOrder, hSeedRaw⟩ :
      ∃ base index : ℕ, (base,index) ∈ shortSeedIndices ∧
        4 * index ∣ x - 1 ∧ x ∣ 1 + base ^ (2 * index) := by
    rcases hSeed with hBinary | hEleven
    · have hmEq : 2 * s = m := by dsimp only [s]; omega
      rw [← hmEq] at hBinary
      have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
      exact ⟨2, s, hsMem,
        four_mul_index_dvd_prime_sub_one_of_binary_seed hxPrime (by omega) hsPrime hsOdd hBinary,
        by simpa only [Nat.add_comm] using hBinary⟩
    · have heEq : 2 * t = e := by dsimp only [t]; omega
      rw [← heEq] at hEleven
      have htOdd : Odd t := Nat.odd_iff.mpr (by dsimp only [t]; omega)
      exact ⟨11, t, htMem,
        four_mul_index_dvd_prime_sub_one_of_eleven_seed hxPrime (by omega) htPrime htOdd hEleven, hEleven⟩
  by_contra! hWeight
  have hxFour : 4 ∣ x - 1 := (dvd_mul_right 4 index).trans hOrder
  obtain ⟨a, k, f, j, g, haLo, haHi, hkHi, hf, hjHi, hg, hrShape, hxShape, hrCap, hxHi⟩ :=
    small_exterior_heavy_link_shapes h hS hm4 he4 hb hCore hx hr hLink hxFour hWeight
  exact not_dvd_of_small_seed_successor_check (small_seed_successor_check_of_weight hb haLo haHi)
    hkHi hf hjHi hg hrShape hrCap hxShape hxHi hIdx hOrder hSeedRaw

#print axioms core45_short_eleven_small_seed_successor_weight_lt_90

end OMA.Erdos1052Z11Core45ShortSeedHeavySuccessor
