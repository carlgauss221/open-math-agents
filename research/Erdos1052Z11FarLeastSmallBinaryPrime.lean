import Erdos1052Z11FarFirstNineValuationBounds
import Erdos1052Z11Core45FiveLargeAtEighteen
import Erdos1052Z11Core45SeedSmallOrders

namespace OMA.Erdos1052Z11FarLeastSmallBinaryPrime

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FiveLargeAtEighteen (core45_five_large_at_eighteen)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FarFirstNineValuationBounds
  (core45_far_first_nine_valuation_bounds core45_far_nine_small_exteriors_outside_binary)

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

/-- The nine small primes outside the binary seed leave exactly the four
small binary divisors. The least one is also least in the full remaining tail. -/
theorem core45_far_least_small_binary_prime {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Q := T.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
    T.card ≤ 18 → G.card ≤ 5 →
      ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 9 ∧
        (∀ r ∈ U, ¬ r ∣ 2 ^ padicValNat 2 n + 1) ∧
        S \ U = S ∩ Q ∧ (S ∩ Q).card = 4 ∧
        ∃ x ∈ S ∩ Q, x ∈ P \ (C ∪ U) ∧ x < 10 ^ 45 ∧ ∀ q ∈ P \ (C ∪ U), x ≤ q := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let Q := T.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
  change T.card ≤ 18 → G.card ≤ 5 → _
  intro hCount hG
  obtain ⟨_, _, _, hTCard, hQCard, _⟩ :=
    core45_far_first_nine_valuation_bounds h hS hm4 he4 hb hCore hAbsent hCount hG
  change T.card = 18 at hTCard
  change (S ∩ Q).card = 4 at hQCard
  have hGCard : G.card = 5 := hG.antisymm
    (core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount)
  have hCounts : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSCard : S.card = 13 := by omega
  obtain ⟨U, hUS, hUCard, hNo⟩ :=
    core45_far_nine_small_exteriors_outside_binary h hS hm4 he4 hb hCore hAbsent hCount hG
  change U ⊆ S at hUS
  have hRestCard : (S \ U).card = 4 := by
    rw [Finset.card_sdiff_of_subset hUS, hSCard, hUCard]
  have hSub : S ∩ Q ⊆ S \ U := by
    intro p hp
    obtain ⟨hpS, hpQ⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hNo p hpU
      ((Finset.mem_filter.mp hpQ).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))⟩
  have hPartition : S \ U = S ∩ Q :=
    (Finset.eq_of_subset_of_card_le hSub (hRestCard.trans hQCard.symm).le).symm
  have hNE : (S ∩ Q).Nonempty := Finset.card_pos.mp (by omega)
  let x := (S ∩ Q).min' hNE
  have hx : x ∈ S ∩ Q := Finset.min'_mem _ hNE
  obtain ⟨hxS, hxNotU⟩ := Finset.mem_sdiff.mp (hPartition.symm ▸ hx)
  obtain ⟨hxT, hxLe⟩ := Finset.mem_filter.mp hxS
  obtain ⟨hxP, hxNotC⟩ := Finset.mem_sdiff.mp hxT
  have hxOut : x ∈ P \ (C ∪ U) :=
    Finset.mem_sdiff.mpr ⟨hxP, fun hxUnion => (Finset.mem_union.mp hxUnion).elim hxNotC hxNotU⟩
  have hxHi : x < 10 ^ 45 := by
    obtain ⟨hxTwo, hxFactors⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hxP).1
    have hxOdd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hxFactors).odd_of_ne_two hxTwo)
    have hEven : ((10 : ℕ) ^ 45) % 2 = 0 := by decide +kernel
    omega
  refine ⟨U, hUS, hUCard, hNo, hPartition, hQCard, x, hx, hxOut, hxHi, ?_⟩
  intro q hq
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  by_cases hqSmall : q ≤ 10 ^ 45
  · have hqS : q ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hqP, fun hqC => hqOut (Finset.mem_union_left _ hqC)⟩, hqSmall⟩
    have hqRest : q ∈ S \ U :=
      Finset.mem_sdiff.mpr ⟨hqS, fun hqU => hqOut (Finset.mem_union_right _ hqU)⟩
    exact Finset.min'_le _ _ (hPartition ▸ hqRest)
  · exact hxLe.trans (Nat.lt_of_not_ge hqSmall).le

end OMA.Erdos1052Z11FarLeastSmallBinaryPrime
