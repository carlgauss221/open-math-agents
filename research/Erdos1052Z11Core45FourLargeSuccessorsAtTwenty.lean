import Erdos1052Z11Core45FourLargeAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45FourLargeSuccessorsAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FourLargeAtTwenty (core45_four_large_at_twenty)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_at_twenty)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

/-- If the large nonseed is unique, no large binary successor can contain a large exterior factor. -/
theorem core45_single_large_nonseed_no_binary_supplier_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ n.factorization 11)
    T.card ≤ 20 → N.card = 1 → ∀ p ∈ B, ∀ q ∈ G, ¬ q ∣ p + 1 := by
  intro P T G m B N hCount hN p hp q hq hDiv
  let e := n.factorization 11
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hpG := Finset.mem_of_mem_filter _ hp
  have hpP := hGP hpG
  have hqP := hGP hq
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  obtain ⟨hqPrime, hqTwo⟩ := hP q hqP
  have hqEleven := (Finset.mem_filter.mp hqP).2
  have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hq,
    fun hd => hNoBinary q hqPrime hqTwo hqEleven hd p hpP hDiv,
    fun hd => hNoEleven q hqPrime hqTwo hqEleven hd p hpP hDiv⟩
  have hWeight : m - 3229 ≤ padicValNat 2 (q + 1) :=
    (((core45_nonseed_at_twenty h hS hm4 he4 hb hCore hCount).2 hN).2 q hqN)
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hReject := (core45_nonseed_supplier_facts_of_weight_cutoff (loss := 0)
    h hS hm4 he4 hb hCore (by change 12 * (0 + 6) ≤ m; omega)).2.2.1
  exact hReject q hqN (by change m / 3 - 0 ≤ padicValNat 2 (q + 1); omega)
    p hpG hDiv ((Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))

/-- At four large exteriors, neither binary successor can contain a large exterior factor. -/
theorem core45_four_large_binary_successors_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 20 → G.card = 4 → ∀ p ∈ B, ∀ q ∈ G, ¬ q ∣ p + 1 := by
  intro P T G m B hCount hG
  exact core45_single_large_nonseed_no_binary_supplier_at_twenty h hS hm4 he4 hb hCore hCount
    (((core45_four_large_at_twenty h hS hm4 he4 hb hCore hCount).2 hG).2.2)

#print axioms core45_single_large_nonseed_no_binary_supplier_at_twenty
#print axioms core45_four_large_binary_successors_at_twenty

end OMA.Erdos1052Z11Core45FourLargeSuccessorsAtTwenty
