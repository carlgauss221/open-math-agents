import Erdos1052Z11NearEightSmallBinaryProduct

namespace OMA.Erdos1052Z11NearNineSmallBinaryProduct

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FiveLargeAtEighteen (core45_five_large_at_eighteen)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11NearFourBinaryIndexCatalogs
  (nearSingleSophieFourBinaryIndices nearSingleSophieFourBinaryIndexList
    near_single_sophie_four_binary_index_list_eq)
open OMA.Erdos1052Z11NearEightSmallBinaryProduct (core45_near_counts_and_bounds_of_eight_outside_binary)

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

/-- Nine small exterior primes outside the binary seed determine the small
binary support size when there are seventeen exterior primes or when the
binary half-index is one of the two largest remaining values. -/
theorem core45_near_counts_and_bounds_of_nine_outside_binary {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Q := T.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
    T.card ≤ 18 → G.card ≤ 5 →
      (∃ U : Finset ℕ, U ⊆ S ∧ U.card = 9 ∧ ∀ p ∈ U, ¬ p ∣ 2 ^ padicValNat 2 n + 1) →
      padicValNat 2 n / 2 ∈ nearSingleSophieFourBinaryIndices ∧
        padicValNat 2 n ≤ 5318 ∧ n.factorization 11 ≤ 13332 ∧
        17 ≤ T.card ∧ (S ∩ Q).card ≤ 4 ∧ (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 180 ∧
        (2657 ≤ padicValNat 2 n / 2 → T.card = 18 ∧ (S ∩ Q).card = 4) ∧
        (T.card = 17 →
          (S ∩ Q).card = 3 ∧ (padicValNat 2 n / 2 = 2557 ∨ padicValNat 2 n / 2 = 2591)) := by
  dsimp only
  intro hCount hG hNine
  let T := ((n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))) \
    coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let Q := T.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
  change T.card ≤ 18 at hCount
  change G.card ≤ 5 at hG
  change ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 9 ∧ ∀ p ∈ U, ¬ p ∣ 2 ^ padicValNat 2 n + 1 at hNine
  change padicValNat 2 n / 2 ∈ nearSingleSophieFourBinaryIndices ∧
    padicValNat 2 n ≤ 5318 ∧ n.factorization 11 ≤ 13332 ∧
    17 ≤ T.card ∧ (S ∩ Q).card ≤ 4 ∧ (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 180 ∧
    (2657 ≤ padicValNat 2 n / 2 → T.card = 18 ∧ (S ∩ Q).card = 4) ∧
    (T.card = 17 →
      (S ∩ Q).card = 3 ∧ (padicValNat 2 n / 2 = 2557 ∨ padicValNat 2 n / 2 = 2591))
  obtain ⟨U, hUS, hUCard, hNo⟩ := hNine
  have hEight : ∃ V : Finset ℕ, V ⊆ S ∧ V.card = 8 ∧
      ∀ p ∈ V, ¬ p ∣ 2 ^ padicValNat 2 n + 1 := by
    obtain ⟨V, hVU, hVCard⟩ := Finset.exists_subset_card_eq (show 8 ≤ U.card by omega)
    exact ⟨V, hVU.trans hUS, hVCard, fun p hp => hNo p (hVU hp)⟩
  obtain ⟨hs, hm, he, _, _, hQCardLower, hHigh⟩ :=
    core45_near_counts_and_bounds_of_eight_outside_binary h hS hm4 he4 hb hCore hc hcD hCount hG hEight
  change 3 ≤ (S ∩ Q).card at hQCardLower
  change 2657 ≤ padicValNat 2 n / 2 → 4 ≤ (S ∩ Q).card ∧ 17 ≤ T.card at hHigh
  have hGSize : 5 ≤ G.card := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSub : S ∩ Q ⊆ S \ U := by
    intro p hp
    obtain ⟨hpS, hpQ⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hNo p hpU
      ((Finset.mem_filter.mp hpQ).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))⟩
  have hSubCard := Finset.card_le_card hSub
  rw [Finset.card_sdiff_of_subset hUS, hUCard] at hSubCard
  have hQCard : (S ∩ Q).card ≤ 4 := by omega
  have hUpper : (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 180 := by
    calc
      _ ≤ (10 ^ 45) ^ (S ∩ Q).card :=
        Finset.prod_le_pow_card (S ∩ Q) id (10 ^ 45)
          (fun p hp => (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2)
      _ ≤ (10 ^ 45) ^ 4 := Nat.pow_le_pow_right (by decide) hQCard
      _ = 10 ^ 180 := by rw [← pow_mul]
  refine ⟨hs, hm, he, by omega, hQCard, hUpper, ?_, ?_⟩
  · intro hIndex
    have hFour := (hHigh hIndex).1
    omega
  · intro hT
    have hThree : (S ∩ Q).card = 3 := by omega
    have hIndex : padicValNat 2 n / 2 < 2657 :=
      Nat.lt_of_not_ge fun hGe => (by omega : ¬ 4 ≤ (S ∩ Q).card) (hHigh hGe).1
    rw [← near_single_sophie_four_binary_index_list_eq, List.mem_toFinset,
      nearSingleSophieFourBinaryIndexList] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    exact ⟨hThree, by omega⟩

#print axioms core45_near_counts_and_bounds_of_nine_outside_binary

end OMA.Erdos1052Z11NearNineSmallBinaryProduct
