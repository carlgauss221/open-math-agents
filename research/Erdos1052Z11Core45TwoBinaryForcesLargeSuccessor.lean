import Erdos1052Z11Core45FourLargeBlockCofactorsAtTwenty
import Erdos1052Z11Core45FiveLargeAtTwentyExponents
import Erdos1052Z11NearFourLargeAtTwentyResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45TwoBinaryForcesLargeSuccessor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FourLargeBlockCofactorsAtTwenty
  (core45_two_large_binary_impossible_with_block_caps_at_twenty)
open OMA.Erdos1052Z11Core45FiveLargeAtTwentyExponents (core45_five_large_at_twenty_exponents)
open OMA.Erdos1052Z11Core45FourLargeSuccessorsAtTwenty (core45_single_large_nonseed_no_binary_supplier_at_twenty)
open OMA.Erdos1052Z11NearFourLargeAtTwentyResidues
  (near_four_large_at_twenty_residues_of_mem near_four_large_at_twenty_410_product_bound
    near_four_large_at_twenty_early_check)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

/-- If only two of the five large exteriors are binary factors, one of them
must supply a large nonseed. That nonseed has low binary weight, and there
must be at least one other large nonseed. -/
theorem core45_two_large_binary_at_twenty_has_nonseed {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 5 → B.card = 2 → 2 ≤ N.card ∧
      ∃ p ∈ B, ∃ q ∈ N, q ∣ p + 1 ∧ padicValNat 2 (q + 1) ≤ m / 4 + 5 := by
  intro P T G m e B N hCount hG hB
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  have hExp := core45_five_large_at_twenty_exponents h hS hm4 he4 hb hCore hCount hG
  have hProd : (∏ p ∈ S, p) ≤ 10 ^ 548 := hExp.1
  have hIndex := (List.mem_filter.mp hExp.2.2.2.1).1
  have hLink : ∃ p ∈ B, ∃ q ∈ G, q ∣ p + 1 := by
    by_contra! hNone
    have hJoint : (10 : ℕ) ^ 194 * (∏ p ∈ S, p) ≤ (3 * 10 ^ 399) * (3 * 10 ^ 399) :=
      (Nat.mul_le_mul_left _ hProd).trans (by decide +kernel)
    apply core45_two_large_binary_impossible_with_block_caps_at_twenty h hS hm4 he4 hb hCore
      hCount (by omega : 4 ≤ G.card) hB hIndex hNone hJoint
    intro sign
    by_cases hEarly : m / 2 = 2657 ∨ m / 2 = 2659
    · obtain ⟨k, _, hResidue, hLower⟩ := near_four_large_at_twenty_early_check hEarly sign
      exact ⟨k, hResidue, hLower⟩
    · obtain ⟨_, hClear, hSmall | hSmall | hSize⟩ := near_four_large_at_twenty_residues_of_mem hIndex sign
      · exact (hEarly (Or.inl hSmall)).elim
      · exact (hEarly (Or.inr hSmall)).elim
      · have hCap : (3 : ℕ) * 10 ^ 399 ≤ 10 ^ 410 := by decide +kernel
        refine ⟨405, (Nat.add_le_add_left hCap _).trans_lt hClear, ?_⟩
        exact (Nat.mul_le_mul_left _ hCap).trans_lt
          (near_four_large_at_twenty_410_product_bound.trans_le hSize)
  obtain ⟨p, hp, q, hq, hd⟩ := hLink
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hpP := hGP (Finset.mem_of_mem_filter _ hp)
  have hqP := hGP hq
  obtain ⟨hqPrime, hqTwo⟩ := hP q hqP
  have hqEleven := (Finset.mem_filter.mp hqP).2
  have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hq,
    fun h => hNoBinary q hqPrime hqTwo hqEleven h p hpP hd,
    fun h => hNoEleven q hqPrime hqTwo hqEleven h p hpP hd⟩
  have hmLo : 5006 ≤ m := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hpRaw : p ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hWeight : padicValNat 2 (q + 1) ≤ m / 4 + 5 := by
    by_contra! hHeavy
    exact high_weight_nonseed_supplier_not_binary hm4 hmLo hqPrime.pos (hP p hpP).1 hd
      (by omega) hpRaw
  have hN2 : 2 ≤ N.card := by
    by_contra! hFew
    have hPos := Finset.card_pos.mpr (show N.Nonempty from ⟨q, hqN⟩)
    have hOne : N.card = 1 := by omega
    exact core45_single_large_nonseed_no_binary_supplier_at_twenty h hS hm4 he4 hb hCore
      hCount hOne p hp q hq hd
  exact ⟨hN2, p, hp, q, hqN, hd, hWeight⟩

#print axioms core45_two_large_binary_at_twenty_has_nonseed

end OMA.Erdos1052Z11Core45TwoBinaryForcesLargeSuccessor
