import Erdos1052Z11FarNinePrefixBudgetAtEighteen
import Erdos1052Z11ThreeLargeNonseedsAtEighteen
import Erdos1052Z11FiveLargeBinarySupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ShortElevenSupportSmall

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNinePrefixBudgetAtEighteen (core45_far_nine_prefix_budget_for_eighteen)
open OMA.Erdos1052Z11ThreeLargeNonseedsAtEighteen (core45_short_eleven_three_large_nonseeds_of_budget)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 512

/-- In a far profile with a short eleven exponent, two binary divisors and
three primes outside both seeds occupy the five large exterior places. -/
theorem core45_short_eleven_support_small {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let Y := (1 + 11 ^ n.factorization 11) / 122
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      (T.filter (fun p => p ∣ Y)) ⊆ T.filter (fun p => p ≤ 10 ^ 45) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let G := T.filter (fun p => 10 ^ 45 < p)
  let Gx := (T.filter (fun p => p ∣ X)).filter (fun p => 10 ^ 45 < p)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  change T.card ≤ 18 → G.card ≤ 5 → (T.filter (fun p => p ∣ Y)) ⊆ S
  intro hCount hGCount
  obtain ⟨U, hU, hUCard, hUSmall, hUSum⟩ :=
    core45_far_nine_prefix_budget_for_eighteen h hS hm4 he4 hb hCore hAbsent
  have hVCard : (T \ U).card ≤ 9 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 9
  obtain ⟨N, hN, hNCard, hNInfo⟩ := core45_short_eleven_three_large_nonseeds_of_budget
    (B := 5 * 10 ^ 45) (L := 151) (K := 9) (A := 873) h hS hm4 he4 hb hCore heShort
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hU hVCard hUSmall hUSum
  have hGxCard : 2 ≤ Gx.card :=
    (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).2
  have hGxG : Gx ⊆ G := by
    intro p hp
    obtain ⟨hpX, hpBig⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpX).1, hpBig⟩
  have hNG : N ⊆ G := by
    intro p hp
    refine Finset.mem_filter.mpr ⟨hN hp, ?_⟩
    exact (by decide : (10 : ℕ) ^ 45 ≤ 5 * 10 ^ 45).trans_lt (hNInfo p hp).1
  have hXRaw : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYRaw : Y ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hGxDvd {p : ℕ} (hp : p ∈ Gx) : p ∣ X :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hDisj : Disjoint Gx N := Finset.disjoint_left.mpr fun p hpX hpN =>
    (hNInfo p hpN).2.1 ((hGxDvd hpX).trans hXRaw)
  have hUnionCard : 5 ≤ (Gx ∪ N).card := by
    rw [Finset.card_union_of_disjoint hDisj, hNCard]
    omega
  have hCover : Gx ∪ N = G :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset hGxG hNG) (hGCount.trans hUnionCard)
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  intro p hp
  obtain ⟨hpT, hpY⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hpT, le_of_not_gt ?_⟩
  intro hpBig
  have hpG : p ∈ G := Finset.mem_filter.mpr ⟨hpT, hpBig⟩
  rw [← hCover] at hpG
  have hpPrime := (hP p (Finset.mem_sdiff.mp hpT).1).1
  rcases Finset.mem_union.mp hpG with hpX | hpN
  · exact (hpPrime.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left (hGxDvd hpX))) hpY
  · exact (hNInfo p hpN).2.2 (hpY.trans hYRaw)

#print axioms core45_short_eleven_support_small

end OMA.Erdos1052Z11ShortElevenSupportSmall
