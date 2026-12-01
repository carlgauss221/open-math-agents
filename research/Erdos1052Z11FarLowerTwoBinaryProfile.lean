import Erdos1052Z11FarLowerTwoBinaryCounts
import Erdos1052Z11FarTwoBinaryTwoNonseedsExclusion
import Erdos1052Z11FarLowerElevenBound
import Erdos1052Z11FiveLargeSupportDistribution
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLowerTwoBinaryProfile

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarLowerTwoBinaryCounts (core45_far_two_large_eleven_of_two_binary_at_26530)
open OMA.Erdos1052Z11FarTwoBinaryTwoNonseedsExclusion (core45_far_three_large_nonseeds_of_two_large_binary)
open OMA.Erdos1052Z11FarLowerElevenBound (core45_far_e_lt_2845_of_two_binary_at_26530)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

/-- Two large binary seed primes force the remaining support counts above 26530. -/
theorem core45_far_two_eleven_three_nonseeds_and_e_le_2842_at_26530 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → B.card = 2 → E.card = 2 ∧ N.card = 3 ∧ e ≤ 2842 := by
  intro P T G m e X Y B E N hCount hm hB
  have hE : 2 ≤ E.card := core45_far_two_large_eleven_of_two_binary_at_26530
    h hS hm4 he4 hb hCore hAbsent hCount hm hB
  have hN : 3 ≤ N.card := core45_far_three_large_nonseeds_of_two_large_binary
    h hS hm4 he4 hb hCore hAbsent hCount hB
  have hG : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime := (hP p (hGP hp)).1
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hParts, hBE, hBN, hEN⟩ := large_seed_support_partition hPrime hBig hm4 he4 hCoprime
  have hCards := congrArg Finset.card hParts
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
    Finset.card_union_of_disjoint hBE] at hCards
  change G.card = B.card + E.card + N.card at hCards
  have hECard : E.card = 2 := by omega
  have heBound := core45_far_e_lt_2845_of_two_binary_at_26530
    h hS hm4 he4 hb hCore hAbsent hCount hm hB hECard.le
  change e < 2845 at heBound
  change e % 4 = 2 at he4
  exact ⟨hECard, by omega, by omega⟩

#print axioms core45_far_two_eleven_three_nonseeds_and_e_le_2842_at_26530

end OMA.Erdos1052Z11FarLowerTwoBinaryProfile
