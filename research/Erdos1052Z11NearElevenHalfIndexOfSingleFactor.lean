import Erdos1052Z11NearEighteenSeedPartition
import Erdos1052Z11NearEighteenExponentWindow
import Erdos1052Z11NearEighteenSophieSupport
import Erdos1052Z11NearSevenLargeElevenSuccessorCoverage
import Erdos1052Z11NearElevenWitnessTable

namespace OMA.Erdos1052Z11NearElevenHalfIndexOfSingleFactor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenSeedPartition (core45_near_seed_partition_at_eighteen)
open OMA.Erdos1052Z11NearEighteenExponentWindow (core45_near_eighteen_exponent_window)
open OMA.Erdos1052Z11NearEighteenLargeSeedProducts (eleven_half_prime_of_normalized_seed_prime)
open OMA.Erdos1052Z11NearSevenLargeElevenIndexCatalog (core45_eleven_half_prime_mem_through_62317)
open OMA.Erdos1052Z11NearEighteenSophieSupport (core45_near_large_eleven_successor_no_small_prime)
open OMA.Erdos1052Z11NearSevenLargeElevenSuccessorCoverage
  (survivorIndices near_eleven_mem_witness_or_survivor)
open OMA.Erdos1052Z11NearElevenWitnessTable (near_eleven_successor_witness)
open OMA.Erdos1052Z11NearElevenSuccessorRows (eleven_successor_row_sound)

/-- A solitary large factor of the normalized eleven seed is the entire
seed. Its successor excludes the witnessed half-indices. -/
theorem core45_near_eleven_half_index_of_single_factor {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 18 → E.card = 1 → e / 2 ∈ survivorIndices := by
  intro P T G e Y E hCount hSingle
  obtain ⟨_, _, _, _, hYProd, _⟩ :=
    core45_near_seed_partition_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  change (∏ p ∈ E, p) = Y at hYProd
  obtain ⟨y, hSingleton⟩ := Finset.card_eq_one.mp hSingle
  have hyE : y ∈ E := hSingleton.symm ▸ Finset.mem_singleton_self y
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hyP : y ∈ P :=
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hyG)).1
  have hyPrime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hyP))
  rw [hSingleton, Finset.prod_singleton] at hYProd
  have hYG : Y ∈ G := hYProd ▸ hyG
  have hYPrime : Y.Prime := hYProd ▸ hyPrime
  obtain ⟨_, _, _, _, heLo, heHi, _⟩ :=
    core45_near_eighteen_exponent_window h hS hm4 he4 hb hCore hc hcD hCount
  change 382 ≤ e at heLo
  change e ≤ 124634 at heHi
  change e % 4 = 2 at he4
  have htPrime : (e / 2).Prime :=
    eleven_half_prime_of_normalized_seed_prime he4 (by omega) hYPrime
  have htCatalog := core45_eleven_half_prime_mem_through_62317 h hS hm4 he4 hb hCore
    htPrime (by change e / 2 ≤ 62317; omega)
  rcases near_eleven_mem_witness_or_survivor htCatalog with htWitness | htSurvivor
  · obtain ⟨r, hRow, hrPrime⟩ := near_eleven_successor_witness htWitness
    obtain ⟨hrOdd, hrEleven, hrSmall, hrDvd⟩ := eleven_successor_row_sound hRow
    have hrTwo : r ≠ 2 := by have := Nat.odd_iff.mp hrOdd; omega
    have heEq : 2 * (e / 2) = e := by omega
    change r ∣ (1 + 11 ^ (2 * (e / 2))) / 122 + 1 at hrDvd
    rw [heEq] at hrDvd
    exact (core45_near_large_eleven_successor_no_small_prime h hS hm4 he4 hb hCore hc hcD
      hYPrime (Finset.mem_filter.mp hYG).2 (dvd_refl Y) hrPrime hrTwo hrEleven hrSmall hrDvd).elim
  · exact List.mem_toFinset.mpr htSurvivor

#print axioms core45_near_eleven_half_index_of_single_factor

end OMA.Erdos1052Z11NearElevenHalfIndexOfSingleFactor
