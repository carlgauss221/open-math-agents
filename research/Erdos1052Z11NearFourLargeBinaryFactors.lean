import Erdos1052Z11NearThreeBinaryResidualRows
import Erdos1052Z11NearResidualSophieFermat
import Erdos1052Z11NearBothSophieWitnessTable
import Erdos1052Z11NearBothBinaryBlocksOfWitnesses
import Erdos1052Z11NearThreeLargeBinaryFactors
import Erdos1052Z11Core45NoSmallSeedDivisor

namespace OMA.Erdos1052Z11NearFourLargeBinaryFactors

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenExponentWindow (core45_near_eighteen_exponent_window)
open OMA.Erdos1052Z11NearEighteenThreeBinaryCoverage (near_binary_mem_early_exception_paired_or_survivor)
open OMA.Erdos1052Z11NearBothSophieWitnessTable (near_both_witnesses_of_paired_mem)
open OMA.Erdos1052Z11NearBothBinaryBlocksOfWitnesses
  (core45_near_both_binary_blocks_composite_of_witnesses
    core45_near_both_binary_blocks_composite_at_16193
    core45_near_both_binary_blocks_composite_of_witness_and_nonprime)
open OMA.Erdos1052Z11NearEarlySophieBlocks (core45_binary_blocks_composite_of_near_early_index)
open OMA.Erdos1052Z11Core45BinaryNot99074 (core45_binary_ne_99074)
open OMA.Erdos1052Z11FarBinaryBlockLargeCounts (core45_large_binary_count_of_seed_split_without_small_factors)
open OMA.Erdos1052Z11NearNoSmallSeedAtEighteen (core45_near_small_avoid_both_seeds_at_eighteen)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11NearThreeBinaryResidualRows
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)
open OMA.Erdos1052Z11NearEighteenSeedPartition (core45_near_seed_partition_at_eighteen)
open OMA.Erdos1052Z11NearResidualSophieFermat (residualFermatIndices not_prime_of_residual_fermat_mem)

set_option maxRecDepth 20000

private theorem residual_complements_covered : residualSuccessorRows.all (fun row =>
    residualFermatIndices.contains (row.1, !row.2.1)) = true := by
  decide +kernel

private theorem residual_complement_not_prime {s p : ℕ} {sign : Bool}
    (hRow : (s, sign, p) ∈ residualSuccessorRows) : ¬ (sophieNormalizedBlock s (!sign)).Prime :=
  not_prime_of_residual_fermat_mem
    (List.contains_iff_mem.mp (List.all_eq_true.mp residual_complements_covered (s, sign, p) hRow))

private theorem core45_near_both_binary_blocks_composite_at_eighteen {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    T.card ≤ 18 → ∃ A D : ℕ, A * D = (2 ^ m + 1) / 5 ∧
      1 < A ∧ 1 < D ∧ ¬ A.Prime ∧ ¬ D.Prime := by
  intro P T m hCount
  obtain ⟨_, _, _, hCatalog, _, _, _⟩ :=
    core45_near_eighteen_exponent_window h hS hm4 he4 hb hCore hc hcD hCount
  rcases near_binary_mem_early_exception_paired_or_survivor hCatalog with
    hEarly | hGold | hSpecial | hPaired | hSurvivor
  · exact core45_binary_blocks_composite_of_near_early_index h hS hm4 he4 hb hCore hEarly
  · exact core45_near_both_binary_blocks_composite_at_16193 h hS hm4 he4 hb hCore hc hcD hCount hGold
  · change m / 2 = 49537 at hSpecial
    change m % 4 = 2 at hm4
    exact (core45_binary_ne_99074 h hS hm4 he4 hb hCore (by omega)).elim
  · obtain ⟨rPlus, rMinus, hPlus, hMinus⟩ := near_both_witnesses_of_paired_mem hPaired
    exact core45_near_both_binary_blocks_composite_of_witnesses h hS hm4 he4 hb hCore hc hcD
      hCount hPlus hMinus
  · rcases small_divisor_or_residual_successor_of_mem hSurvivor with ⟨d, hMem⟩ | ⟨sign, p, hRow⟩
    · obtain ⟨hdLo, hdHi, hdDvd⟩ := small_binary_divisor_of_mem hMem
      change d ∣ ((2 : ℕ) ^ (2 * (m / 2)) + 1) / 5 at hdDvd
      change m % 4 = 2 at hm4
      rw [show 2 * (m / 2) = m by omega] at hdDvd
      exact ((core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hdLo hdHi).1 hdDvd).elim
    · simpa only [Bool.not_not] using core45_near_both_binary_blocks_composite_of_witness_and_nonprime
        (sign := !sign) h hS hm4 he4 hb hCore hc hcD hCount
        (by simpa only [Bool.not_not] using residual_successor_check_of_mem hRow)
        (residual_complement_not_prime hRow)

/-- Both normalized binary blocks need at least two large factors.
With two large exteriors outside the seeds this leaves exactly one eleven factor. -/
theorem core45_near_four_large_binary_factors_at_eighteen {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 4 ≤ B.card ∧ 1 ≤ N.card ∧ N.card ≤ 2 ∧
      (N.card = 2 → B.card = 4 ∧ E.card = 1) ∧
      (N.card = 1 → (B.card = 4 ∧ E.card = 2) ∨ (B.card = 5 ∧ E.card = 1)) := by
  intro P T G m e X Y B E N hCount
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  obtain ⟨A, D, hAD, hA, hD, hNotA, hNotD⟩ :=
    core45_near_both_binary_blocks_composite_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  have hAvoid := core45_near_small_avoid_both_seeds_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  have hNoX (p : ℕ) (hp : p ∈ S) (hDvd : p ∣ X) : False :=
    (hAvoid p hp).1 (hDvd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hB : 4 ≤ B.card :=
    (core45_large_binary_count_of_seed_split_without_small_factors
      h hS hm4 he4 hb hCore hA hD hAD.symm hNoX).2 hNotA hNotD
  obtain ⟨_, _, _, _, _, _, hE, hCard, hNonempty, _, _, _, _⟩ :=
    core45_near_seed_partition_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  change 1 ≤ E.card at hE
  change B.card + E.card + N.card = 7 at hCard
  have hN : 1 ≤ N.card := Finset.card_pos.mpr hNonempty
  refine ⟨hB, hN, by omega, fun hTwo => ⟨by omega, by omega⟩, ?_⟩
  intro hOne
  by_cases hB4 : B.card = 4
  · exact Or.inl ⟨hB4, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

#print axioms core45_near_four_large_binary_factors_at_eighteen

end OMA.Erdos1052Z11NearFourLargeBinaryFactors
