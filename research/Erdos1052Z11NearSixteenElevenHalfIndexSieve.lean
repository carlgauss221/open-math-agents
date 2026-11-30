import Erdos1052Z11NearElevenWitnessCardinality
import Erdos1052Z11NearUpperPrimeCount
import Erdos1052Z11NearSixteenElevenBound
import Erdos1052Z11NearSixteenNoBinarySquare
import Erdos1052Z11Core45NoSmallSeedDivisor

namespace OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValid eleven_witness_dvd_of_check)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors far_sixteen_eleven_half_index_survivors)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11NearSixteenRelativeSeedBound (core45_near_sixteen_eleven_ge_838)
open OMA.Erdos1052Z11NearSixteenElevenBound (core45_near_sixteen_eleven_lt_41075)
open OMA.Erdos1052Z11NearSixteenNoBinarySquare (core45_near_sixteen_prime_half_indices)
open OMA.Erdos1052Z11NearSixteenLowHalfIndices (nearRefinedLowBinarySurvivors core45_near_sixteen_refined_low_half_indices)

open OMA.Erdos1052Z11NearElevenWitnessCardinality
  (upperWitnessRows upperWitnessIndices upper_complement_card)
open OMA.Erdos1052Z11NearUpperPrimeCount (upper_eleven_prime_interval_card)

private theorem upperWitnessRows_valid : upperWitnessRows.all elevenWitnessValid = true := by
  simp only [upperWitnessRows, List.all_append,
    Erdos1052Z11NearElevenWitnessPage0.rows_valid, Erdos1052Z11NearElevenWitnessPage1.rows_valid,
    Erdos1052Z11NearElevenWitnessPage2.rows_valid, Erdos1052Z11NearElevenWitnessPage3.rows_valid,
    Erdos1052Z11NearElevenWitnessPage4.rows_valid, Erdos1052Z11NearElevenWitnessPage5.rows_valid,
    Bool.and_self]

/-- Half-indices in the extended range with a verified divisor below the cutoff. -/
def nearUpperElevenExcluded : Finset ℕ := upperWitnessIndices

/-- The earlier sieve covers the first interval. The new witnesses reduce the second. -/
def nearSixteenElevenSurvivors : Finset ℕ :=
  elevenSurvivors ∪ (((Finset.Ico 1382 20538).filter Nat.Prime) \ nearUpperElevenExcluded)

/-- The two disjoint intervals leave 1043 possible eleven half-indices. -/
theorem near_sixteen_eleven_survivors_card : nearSixteenElevenSurvivors.card = 1043 := by
  have hUpper : (((Finset.Ico 1382 20538).filter Nat.Prime) \ nearUpperElevenExcluded).card = 1014 :=
    upper_complement_card upper_eleven_prime_interval_card
  have hBelow : ∀ t ∈ elevenSurvivors, t < 1382 := by decide +kernel
  have hDisjoint : Disjoint elevenSurvivors (((Finset.Ico 1382 20538).filter Nat.Prime) \ nearUpperElevenExcluded) := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht hu
    have hInterval := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
    exact (hBelow t ht).not_ge (Finset.mem_Ico.mp hInterval).1
  rw [nearSixteenElevenSurvivors, Finset.card_union_of_disjoint hDisjoint,
    hUpper,
    show elevenSurvivors.card = 29 by decide +kernel]

private theorem upper_divisor_witness {t : ℕ} (ht : t < 20538) (hm : t ∈ nearUpperElevenExcluded) :
    ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (1 + 11 ^ (2 * t)) / 122 := by
  change t ∈ (upperWitnessRows.map Prod.fst).toFinset at hm
  obtain ⟨⟨u, d⟩, hRow, hu⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  change u = t at hu
  subst u
  exact ⟨d, eleven_witness_dvd_of_check ht (List.all_eq_true.mp upperWitnessRows_valid (t,d) hRow)⟩

/-- Both half-indices lie in the remaining finite sets for the close profile. -/
theorem core45_near_sixteen_half_indices_mem {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      padicValNat 2 n / 2 ∈ nearRefinedLowBinarySurvivors ∧ n.factorization 11 / 2 ∈ nearSixteenElevenSurvivors := by
  dsimp only
  intro hCount
  refine ⟨core45_near_sixteen_refined_low_half_indices h hS hm4 he4 hb hCore hc hcD hCount, ?_⟩
  let e := n.factorization 11
  let t := e / 2
  change t ∈ nearSixteenElevenSurvivors
  have heLo : 838 ≤ e := core45_near_sixteen_eleven_ge_838 h hS hm4 he4 hb hCore hc hcD hCount
  have heHi : e < 41075 := core45_near_sixteen_eleven_lt_41075 h hS hm4 he4 hb hCore hc hcD hCount
  have htLo : 419 ≤ t := by dsimp only [t]; omega
  have htHi : t < 20538 := by dsimp only [t]; omega
  have htPrime : t.Prime := (core45_near_sixteen_prime_half_indices h hS hm4 he4 hb hCore hc hcD hCount).2
  have heEq : 2 * t = e := by dsimp only [t, e]; omega
  have hNoWitness (hd : ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (1 + 11 ^ (2 * t)) / 122) : False := by
    obtain ⟨d, hdOne, hdHi, hdDiv⟩ := hd
    rw [heEq] at hdDiv
    exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hdOne
      (hdHi.trans (by decide))).2 hdDiv
  apply Finset.mem_union.mpr
  by_cases htSmall : t < 1382
  · exact Or.inl ((far_sixteen_eleven_half_index_survivors htPrime htLo htSmall).resolve_right hNoWitness)
  · exact Or.inr (Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt htSmall, htHi⟩, htPrime⟩,
        fun htExcluded => hNoWitness (upper_divisor_witness htHi htExcluded)⟩)

#print axioms near_sixteen_eleven_survivors_card
#print axioms core45_near_sixteen_half_indices_mem

end OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve
