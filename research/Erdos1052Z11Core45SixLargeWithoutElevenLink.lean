import Erdos1052Z11Core45FiveLargeElevenSupport
import Erdos1052Z11Core45FiveLargeSeedWeight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SixLargeWithoutElevenLink

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45FiveLargeSeedWeight (core45_twenty_seed_weight_budget)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11SuccessorClusterWeight (successor_cluster_weight_le)
open private split_successor_clusters from Erdos1052Z11Core45FiveLargeElevenSupport

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

/-- When the three large nonseeds reach only two binary terminal primes,
they form clusters of one and two members. -/
theorem core45_six_large_nonseed_weight_le_of_no_eleven_link {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → B.card = 2 → N.card = 3 →
      (∀ r ∈ N, ∀ y ∈ E, ¬ r ∣ y + 1) →
      (∑ r ∈ N, padicValNat 2 (r + 1)) ≤ m / 2 + m / 4 + 9 := by
  intro P T G m e B E N hCount hG hB hN hNoLink
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let U := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hmLo : 5314 ≤ m := by omega
  obtain ⟨hUCard, hVal⟩ := core45_twenty_seed_weight_budget h hS hm4 he4 hb hCore hCount
  change U.card ≤ 20 - G.card at hUCard
  change m ≤ 379 + (G.card - N.card) + (U.card + 150 * (20 - G.card - U.card)) +
    ∑ p ∈ N, w p at hVal
  have hBudget : m + 149 * U.card ≤ 2482 + ∑ p ∈ N, w p := by omega
  obtain ⟨hPrimeG, hNext, _, hBinCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 0) h hS hm4 he4 hb hCore
      (by change 12 * (0 + 6) ≤ m; omega)
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  obtain ⟨hPartition, _, hBN, _⟩ :=
    large_seed_support_partition (fun p hp => (hPrimeG p hp).1) hBig hm4 he4
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  change G = (B ∪ E) ∪ N at hPartition
  have hRaw (p : ℕ) (hp : p ∈ B) : p ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  obtain ⟨u, v, huv, hBPair⟩ := Finset.card_eq_two.mp hB
  have huB : u ∈ B := hBPair.symm ▸ Finset.mem_insert_self _ _
  have hvB : v ∈ B := hBPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have huN : u ∉ N := fun hp => Finset.disjoint_left.mp hBN huB hp
  have hvN : v ∉ N := fun hp => Finset.disjoint_left.mp hBN hvB hp
  have hNextPair (p : ℕ) (hp : p ∈ N) :
      ∃ q, (q = u ∨ q = v ∨ q ∈ N) ∧ p + 1 ≤ q ∧ p ∣ q + 1 := by
    obtain ⟨q, hq, hAfter, hDvd⟩ := hNext p hp
    change q ∈ G at hq
    refine ⟨q, ?_, hAfter, hDvd⟩
    rcases Finset.mem_union.mp (hPartition ▸ hq) with hqSeed | hqN
    · rcases Finset.mem_union.mp hqSeed with hqB | hqE
      · have hqCase : q = u ∨ q = v := by
          simpa only [hBPair, Finset.mem_insert, Finset.mem_singleton] using hqB
        exact hqCase.elim Or.inl (fun heq => Or.inr (Or.inl heq))
      · exact (hNoLink p hp q hqE hDvd).elim
    · exact Or.inr (Or.inr hqN)
  obtain ⟨A, D, hSplit, hDisjoint, hNextA, hNextD⟩ :=
    split_successor_clusters huN hvN huv hNextPair
  have hAN : A ⊆ N := hSplit.symm ▸ Finset.subset_union_left
  have hDN : D ⊆ N := hSplit.symm ▸ Finset.subset_union_right
  have hCards : A.card + D.card = 3 := by
    rw [← Finset.card_union_of_disjoint hDisjoint, ← hSplit, hN]
  have hTerminal {z : ℕ} (hz : z ∈ B) : z + 1 ≤ (2 : ℕ) ^ (m / 2 + 2) := by
    let x := (2 : ℕ) ^ (m / 2 + 1)
    have hzHi : z ≤ x := hBinCap z (hBG hz) (hRaw z hz)
    have hx : 1 ≤ x := Nat.pow_pos Nat.zero_lt_two
    have hCap : (2 : ℕ) ^ (m / 2 + 2) = x * 2 := pow_succ _ _
    omega
  have hCluster {C : Finset ℕ} {z : ℕ}
      (hCN : C ⊆ N) (hz : z ∈ B)
      (hNextC : ∀ p ∈ C, ∃ q ∈ insert z C, p + 1 ≤ q ∧ p ∣ q + 1) :
      (∑ p ∈ C, w p) ≤ m / 2 + 2 + C.card := by
    have hPrime (p : ℕ) (hp : p ∈ C) := hPrimeG p (hNG (hCN hp))
    apply successor_cluster_weight_le (fun p hp => (hPrime p hp).1)
      (fun p hp => (hPrime p hp).1.odd_of_ne_two (hPrime p hp).2)
      (fun hMem => Finset.disjoint_left.mp hBN hz (hCN hMem)) ?_ (hTerminal hz)
    intro p hp
    obtain ⟨q, hq, _, hDvd⟩ := hNextC p hp
    exact ⟨q, hq, hDvd⟩
  have hSingle {C : Finset ℕ} {z : ℕ} (hCN : C ⊆ N) (hz : z ∈ B) (hC : C.card = 1)
      (hNextC : ∀ p ∈ C, ∃ q ∈ insert z C, p + 1 ≤ q ∧ p ∣ q + 1) :
      (∑ p ∈ C, w p) ≤ m / 4 + 5 := by
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hC
    have hp : p ∈ ({p} : Finset ℕ) := Finset.mem_singleton_self p
    obtain ⟨q, hq, hAfter, hDvd⟩ := hNextC p hp
    have hqEq : q = z := by
      rcases Finset.mem_insert.mp hq with h | h
      · exact h
      · have hEq := Finset.mem_singleton.mp h
        omega
    subst q
    rw [Finset.sum_singleton]
    by_contra! hHeavy
    change m / 4 + 5 < padicValNat 2 (p + 1) at hHeavy
    exact high_weight_nonseed_supplier_not_binary hm4 (by omega)
      (hPrimeG p (hNG (hCN hp))).1.pos (hPrimeG z (hBG hz)).1 hDvd (by omega) (hRaw z hz)
  have hSumA := hCluster hAN huB hNextA
  have hSumD := hCluster hDN hvB hNextD
  rw [hSplit, Finset.sum_union hDisjoint] at hBudget
  have hAPos : 0 < A.card := by
    by_contra! hA
    have hEmpty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)
    rw [hEmpty, Finset.sum_empty] at hBudget
    omega
  have hDPos : 0 < D.card := by
    by_contra! hD
    have hEmpty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
    rw [hEmpty, Finset.sum_empty] at hBudget
    omega
  have hTotal : (∑ p ∈ A, w p) + (∑ p ∈ D, w p) ≤ m / 2 + m / 4 + 9 := by
    by_cases hA : A.card = 1
    · have hFirst := hSingle hAN huB hA hNextA
      omega
    · have hSecond := hSingle hDN hvB (by omega) hNextD
      omega
  rw [hSplit, Finset.sum_union hDisjoint]
  exact hTotal

/-- With two large binary factors and no edge to a large eleven factor,
the three large nonseeds split into clusters of sizes one and two.
Each small eleven factor then lowers the allowable binary exponent. -/
theorem core45_six_large_bound_of_no_eleven_link {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let U := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → N.card = 3 →
      (∀ r ∈ N, ∀ y ∈ E, ¬ r ∣ y + 1) →
      m + 596 * U.card ≤ 9962 ∧ U.card ≤ 7 := by
  intro P T S G m e B E N U hCount hG hB hN hNoLink
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hWeight := core45_six_large_nonseed_weight_le_of_no_eleven_link h hS hm4 he4 hb hCore
    hCount hG hB hN hNoLink
  change (∑ p ∈ N, w p) ≤ m / 2 + m / 4 + 9 at hWeight
  obtain ⟨hUCard, hVal⟩ := core45_twenty_seed_weight_budget h hS hm4 he4 hb hCore hCount
  change U.card ≤ 20 - G.card at hUCard
  change m ≤ 379 + (G.card - N.card) + (U.card + 150 * (20 - G.card - U.card)) +
    ∑ p ∈ N, w p at hVal
  omega

#print axioms core45_six_large_nonseed_weight_le_of_no_eleven_link
#print axioms core45_six_large_bound_of_no_eleven_link

end OMA.Erdos1052Z11Core45SixLargeWithoutElevenLink
