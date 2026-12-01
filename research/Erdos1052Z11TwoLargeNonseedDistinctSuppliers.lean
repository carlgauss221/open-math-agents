import Erdos1052Z11SixLargeSeedCountCases
import Erdos1052Z11SixLargeNonseedSupplierFacts
import Erdos1052Z11GeneralSupplierObstructions
import Erdos1052Z11SixLargeCasesBelow2764
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwoLargeNonseedDistinctSuppliers

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11GeneralSupplierObstructions (two_nonseed_chain_exceeds_bounds)
open OMA.Erdos1052Z11SixLargeCasesBelow2764 (core45_binary_ge_5314_at_six_large)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_six_large_nonseed_weight_budget_1408)
open OMA.Erdos1052Z11SixLargeSeedCountCases (core45_six_large_has_binary_nonseed_successor_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

/-- With exactly two large exteriors outside both seeds, one has a binary
seed divisor as its supplier and the other has an eleven seed divisor. -/
theorem core45_two_large_nonseeds_have_binary_and_eleven_suppliers {n b : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 2 →
      ∃ r s p q : ℕ, r ≠ s ∧ N = {r, s} ∧ p ∈ B ∧ q ∈ E ∧ p ≠ q ∧
        r + 1 ≤ p ∧ s + 1 ≤ q ∧ r ∣ p + 1 ∧ s ∣ q + 1 ∧ 2 ^ (m - 1408) ≤ p * q ∧
        padicValNat 2 (r + 1) ≤ m / 4 + 6 ∧
        m ≤ 1408 + padicValNat 2 (r + 1) + padicValNat 2 (s + 1) := by
  intro P T G m e B E N hCount hG hN
  have hmLo : 5314 ≤ m := core45_binary_ge_5314_at_six_large h hS hm4 he4 hb hCore hCount hG
  let loss := m / 3 - (m / 4 + 7)
  have hGate : 12 * (loss + 6) ≤ m := by dsimp only [loss]; omega
  have hThreshold : m / 3 - loss = m / 4 + 7 := by dsimp only [loss]; omega
  obtain ⟨hGPrime, hNext, hNoBinary, hBinaryCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := loss) h hS hm4 he4 hb hCore hGate
  obtain ⟨p, hpB, r, hrN, hrDvd⟩ := core45_six_large_has_binary_nonseed_successor_divisor
    h hS hm4 he4 hb hCore hCount hG
  change p ∈ B at hpB
  change r ∈ N at hrN
  have hpG := Finset.mem_of_mem_filter _ hpB
  obtain ⟨s, hrs, hPair⟩ : ∃ s, r ≠ s ∧ N = {r, s} := by
    obtain ⟨u, v, huv, hPair⟩ := Finset.card_eq_two.mp hN
    have hrPair : r ∈ ({u, v} : Finset ℕ) := hPair ▸ hrN
    rcases Finset.mem_insert.mp hrPair with hrU | hrV
    · subst u
      exact ⟨v, huv, hPair⟩
    · have hrV' := Finset.mem_singleton.mp hrV
      subst v
      exact ⟨u, huv.symm, hPair.trans (Finset.pair_comm _ _)⟩
  have hsN : s ∈ N := by
    rw [hPair]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s)
  obtain ⟨_, _, _, _, _, hBudget⟩ :=
    core45_six_large_nonseed_weight_budget_1408 h hS hm4 he4 hb hCore hCount hG
  change m ≤ 1408 + ∑ t ∈ N, padicValNat 2 (t + 1) at hBudget
  rw [hPair, Finset.sum_pair hrs] at hBudget
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, _, _, _, _, _⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  obtain ⟨p', hp'G, hrBefore, hrDvd'⟩ := hNext r hrN
  have hrP := hGP (Finset.mem_of_mem_filter _ hrN)
  have hpEq : p' = p :=
    hUnique r (hP r hrP).1 (hP r hrP).2 (Finset.mem_filter.mp hrP).2
      p' (hGP hp'G) p (hGP hpG) hrDvd' hrDvd
  rw [hpEq] at hrBefore
  have hFive : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have hpRaw : p ∣ 2 ^ m + 1 := (Finset.mem_filter.mp hpB).2.trans (Nat.div_dvd_of_dvd hFive)
  have hpHi : p ≤ 2 ^ (m / 2 + 1) := hBinaryCap p hpG hpRaw
  have hrWeight : padicValNat 2 (r + 1) ≤ m / 4 + 6 := by
    by_contra! hrHeavy
    have hHeavy : m / 3 - loss ≤ padicValNat 2 (r + 1) := by rw [hThreshold]; omega
    exact hNoBinary r hrN hHeavy p hpG hrDvd hpRaw
  have hsWeight : m / 3 - loss ≤ padicValNat 2 (s + 1) := by rw [hThreshold]; omega
  have hsPrime := hGPrime s (Finset.mem_of_mem_filter _ hsN)
  have hNoInterior : ¬ s ∣ r + 1 := by
    intro hsDiv
    have hWeight : m / 2 + 1 + 1 < padicValNat 2 (s + 1) + padicValNat 2 (r + 1) := by omega
    exact (two_nonseed_chain_exceeds_bounds hsPrime.1 hsPrime.2 hsDiv hrBefore hWeight).not_ge hpHi
  obtain ⟨q, hqG, hsBefore, hsDvd⟩ := hNext s hsN
  have hqOut : q ∉ N := by
    rw [hPair]
    intro hqPair
    rcases Finset.mem_insert.mp hqPair with hqr | hqs
    · exact hNoInterior (hqr ▸ hsDvd)
    · have hEq := Finset.mem_singleton.mp hqs
      omega
  have hGSize (t : ℕ) (ht : t ∈ G) : 122 < t :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp ht).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPartition, _, _, _⟩ :=
    large_seed_support_partition (fun t ht => (hGPrime t ht).1) hGSize hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPartition
  have hqSeed : q ∈ B ∪ E := (Finset.mem_union.mp (hPartition ▸ hqG)).resolve_right hqOut
  have hqNotBinary : q ∉ B := by
    intro hqB
    have hqRaw : q ∣ 2 ^ m + 1 := (Finset.mem_filter.mp hqB).2.trans (Nat.div_dvd_of_dvd hFive)
    exact hNoBinary s hsN hsWeight q hqG hsDvd hqRaw
  have hqE := (Finset.mem_union.mp hqSeed).resolve_left hqNotBinary
  have hpq : p ≠ q := fun hEq => hqNotBinary (hEq ▸ hpB)
  have hJoint : (2 : ℕ) ^ (m - 1408) ≤ p * q := calc
    _ ≤ 2 ^ (padicValNat 2 (r + 1) + padicValNat 2 (s + 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2 ^ padicValNat 2 (r + 1) * 2 ^ padicValNat 2 (s + 1) := pow_add _ _ _
    _ ≤ p * q := Nat.mul_le_mul
      ((Nat.le_of_dvd (Nat.succ_pos r) pow_padicValNat_dvd).trans hrBefore)
      ((Nat.le_of_dvd (Nat.succ_pos s) pow_padicValNat_dvd).trans hsBefore)
  exact ⟨r, s, p, q, hrs, hPair, hpB, hqE, hpq, hrBefore, hsBefore, hrDvd, hsDvd, hJoint,
    hrWeight, by omega⟩

/-- The suppliers of the two large exterior primes outside both seeds are
distinct members of the seed supports. The first belongs to the binary seed. -/
theorem core45_two_large_nonseeds_have_distinct_seed_suppliers {n b : ℕ}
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
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 2 →
      ∃ r s p q : ℕ, r ≠ s ∧ N = {r, s} ∧ p ∈ B ∧ q ∈ B ∪ E ∧ p ≠ q ∧
        r + 1 ≤ p ∧ s + 1 ≤ q ∧ r ∣ p + 1 ∧ s ∣ q + 1 ∧ 2 ^ (m - 1408) ≤ p * q := by
  intro P T G m e B E N hCount hG hN
  obtain ⟨r, s, p, q, hrs, hPair, hpB, hqE, hpq, hrBefore, hsBefore, hrDvd, hsDvd, hJoint, _, _⟩ :=
    core45_two_large_nonseeds_have_binary_and_eleven_suppliers h hS hm4 he4 hb hCore hCount hG hN
  exact ⟨r, s, p, q, hrs, hPair, hpB, Finset.mem_union_right _ hqE, hpq,
    hrBefore, hsBefore, hrDvd, hsDvd, hJoint⟩

#print axioms core45_two_large_nonseeds_have_binary_and_eleven_suppliers
#print axioms core45_two_large_nonseeds_have_distinct_seed_suppliers

end OMA.Erdos1052Z11TwoLargeNonseedDistinctSuppliers
