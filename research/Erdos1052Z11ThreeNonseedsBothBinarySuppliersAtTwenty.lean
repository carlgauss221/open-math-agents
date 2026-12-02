import Erdos1052Z11TwoBinaryFreeSuccessorExclusionAtTwenty
import Erdos1052Z11OneBinarySupplierCasesAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThreeNonseedsBothBinarySuppliersAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11OneBinarySupplierCasesAtTwenty (core45_one_binary_supplier_cases_at_twenty)
open OMA.Erdos1052Z11TwoBinaryFreeSuccessorExclusionAtTwenty
  (core45_two_binary_free_successor_impossible_at_twenty)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

/-- In the six-large profile with three nonseeds, each of the two binary
seed factors supplies a large nonseed. -/
theorem core45_three_nonseeds_both_binary_suppliers_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 3 →
      B.card = 2 ∧ ∀ q ∈ B, ∃ r ∈ N, r ∣ q + 1 := by
  intro P T G m e B N hCount hG hN
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  have hCases := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hB : B.card = 2 := by omega
  refine ⟨hB, fun q hqB => ?_⟩
  by_contra! hFree
  have hm := (core45_one_binary_supplier_cases_at_twenty (q := q)
    h hS hm4 he4 hb hCore hCount hG hN hqB hFree).2
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, _, hNoBinary, _, _, _, hNoElevenSeed⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hqP := hGP (Finset.mem_of_mem_filter _ hqB)
  have hNoQ : ∀ u ∈ G, ¬ u ∣ q + 1 := by
    intro u hu hd
    have huP := hGP hu
    obtain ⟨huPrime, huTwo⟩ := hP u huP
    have hu11 := (Finset.mem_filter.mp huP).2
    have huN : u ∈ N := Finset.mem_filter.mpr ⟨hu,
      fun hBin => hNoBinary u huPrime huTwo hu11 hBin q hqP hd,
      fun hEl => hNoElevenSeed u huPrime huTwo hu11 hEl q hqP hd⟩
    exact hFree u huN hd
  exact core45_two_binary_free_successor_impossible_at_twenty
    h hS hm4 he4 hb hCore hm hCount hG hB hqB hNoQ

/-- The two binary factors supply distinct large nonseeds. -/
theorem core45_three_nonseeds_distinct_binary_links_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 3 →
      ∃ p q r s : ℕ, p ≠ q ∧ B = {p, q} ∧ r ≠ s ∧ r ∈ N ∧ s ∈ N ∧
        r ∣ p + 1 ∧ s ∣ q + 1 := by
  intro P T G m e B N hCount hG hN
  obtain ⟨hB, hLinks⟩ := core45_three_nonseeds_both_binary_suppliers_at_twenty
    h hS hm4 he4 hb hCore hCount hG hN
  change B.card = 2 at hB
  obtain ⟨p, q, hpq, hPair⟩ := Finset.card_eq_two.mp hB
  have hpB : p ∈ B := by rw [hPair]; simp
  have hqB : q ∈ B := by rw [hPair]; simp
  obtain ⟨r, hrN, hrDvd⟩ := hLinks p hpB
  obtain ⟨s, hsN, hsDvd⟩ := hLinks q hqB
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, _, _, _, _, _⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hpP := hGP (Finset.mem_of_mem_filter _ hpB)
  have hqP := hGP (Finset.mem_of_mem_filter _ hqB)
  have hrP := hGP (Finset.mem_of_mem_filter _ hrN)
  obtain ⟨hrPrime, hrTwo⟩ := hP r hrP
  have hrs : r ≠ s := fun heq =>
    hpq (hUnique r hrPrime hrTwo (Finset.mem_filter.mp hrP).2 p hpP q hqP hrDvd (heq.symm ▸ hsDvd))
  exact ⟨p, q, r, s, hpq, hPair, hrs, hrN, hsN, hrDvd, hsDvd⟩

#print axioms core45_three_nonseeds_both_binary_suppliers_at_twenty
#print axioms core45_three_nonseeds_distinct_binary_links_at_twenty

end OMA.Erdos1052Z11ThreeNonseedsBothBinarySuppliersAtTwenty
