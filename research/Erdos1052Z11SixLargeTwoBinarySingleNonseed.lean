import Erdos1052Z11Core45FourLargeBlockCofactorsAtTwenty
import Erdos1052Z11Core45SixLargeAtTwentyBounds
import Erdos1052Z11HighWeightNonseedSuppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeTwoBinarySingleNonseed

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_binary_bound)
open OMA.Erdos1052Z11Core45FourLargeBlockCofactorsAtTwenty
  (core45_two_large_binary_impossible_with_block_caps_at_twenty)
open OMA.Erdos1052Z11Core45FourLargeSuccessorsAtTwenty
  (core45_single_large_nonseed_no_binary_supplier_at_twenty)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11FarFourLargeAtTwentyResidues
  (far_four_large_at_twenty_residues_of_mem far_four_large_at_twenty_product_bound)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4000

/-- With six large exteriors and exactly two large binary factors, one of
those factors supplies a large nonseed of bounded binary successor weight. -/
theorem core45_six_large_two_binary_has_large_nonseed_supplier {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → m ≤ 114966 → (∏ p ∈ S, p) ≤ 10 ^ 503 →
      ∃ p ∈ B, ∃ q ∈ N, q ∣ p + 1 ∧ padicValNat 2 (q + 1) ≤ m / 4 + 5 := by
  intro P T G S m e B N hCount hG hB _hmUpper hSProd
  change m % 4 = 2 at hm4
  have hmHi : m ≤ 109630 := (core45_six_large_at_twenty_binary_bound h hS hm4 he4 hb hCore hCount hG).trans
    (by decide)
  have hsCatalog := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore hmHi).1
  have hJoint : (10 : ℕ) ^ 194 * (∏ p ∈ S, p) ≤ 10 ^ 365 * 10 ^ 365 :=
    (Nat.mul_le_mul_left _ hSProd).trans (by decide +kernel)
  have hLink : ∃ p ∈ B, ∃ q ∈ G, q ∣ p + 1 := by
    by_contra! hNoLarge
    exact core45_two_large_binary_impossible_with_block_caps_at_twenty
      (cap := 10 ^ 365) h hS hm4 he4 hb hCore hCount (by omega : 4 ≤ G.card) hB hsCatalog
      hNoLarge hJoint (fun sign => by
        obtain ⟨hResidue, hLower⟩ := far_four_large_at_twenty_residues_of_mem hsCatalog sign
        exact ⟨360, hResidue, far_four_large_at_twenty_product_bound.trans_le hLower⟩)
  obtain ⟨p, hpB, q, hqG, hDvd⟩ := hLink
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hpP := hGP (Finset.mem_of_mem_filter _ hpB)
  have hqP := hGP hqG
  obtain ⟨hqPrime, hqTwo⟩ := hP q hqP
  have hqEleven := (Finset.mem_filter.mp hqP).2
  have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hqG,
    fun hd => hNoBinary q hqPrime hqTwo hqEleven hd p hpP hDvd,
    fun hd => hNoEleven q hqPrime hqTwo hqEleven hd p hpP hDvd⟩
  have hpRaw : p ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hpB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hmLo : 5006 ≤ m := by
    have hsLo : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    omega
  have hWeight : padicValNat 2 (q + 1) ≤ m / 4 + 5 := by
    by_contra! hHeavy
    exact high_weight_nonseed_supplier_not_binary hm4 hmLo hqPrime.pos (hP p hpP).1 hDvd
      (by omega) hpRaw
  exact ⟨p, hpB, q, hqN, hDvd, hWeight⟩

/-- With six large exteriors and one nonseed, the two-Sophie-block
obstruction excludes exactly two large binary factors throughout the stated
exponent and small-product bounds. -/
theorem core45_six_large_single_nonseed_binary_card_ne_two {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      m ≤ 114966 → (∏ p ∈ S, p) ≤ 10 ^ 503 → B.card ≠ 2 := by
  intro P T G S m e B N hCount hG hN hmUpper hSProd hB
  obtain ⟨p, hpB, q, hqN, hDvd, _⟩ :=
    core45_six_large_two_binary_has_large_nonseed_supplier h hS hm4 he4 hb hCore
      hCount hG hB hmUpper hSProd
  exact core45_single_large_nonseed_no_binary_supplier_at_twenty h hS hm4 he4 hb hCore
    hCount hN p hpB q (Finset.mem_of_mem_filter _ hqN) hDvd

#print axioms core45_six_large_two_binary_has_large_nonseed_supplier
#print axioms core45_six_large_single_nonseed_binary_card_ne_two

end OMA.Erdos1052Z11SixLargeTwoBinarySingleNonseed
