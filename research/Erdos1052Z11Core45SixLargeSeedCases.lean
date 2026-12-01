import Erdos1052Z11SixLargeSingleElevenNonseed
import Erdos1052Z11SixLargeTwoBinarySingleNonseed
import Erdos1052Z11SixLargeElevenSupportAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SixLargeSeedCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_support_at_twenty)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11SixLargeSingleElevenNonseed (core45_six_large_single_eleven_and_nonseed_impossible)
open OMA.Erdos1052Z11SixLargeTwoBinarySingleNonseed (core45_six_large_single_nonseed_binary_card_ne_two)
open OMA.Erdos1052Z11SixLargeElevenSupportAtTwenty (core45_six_large_eleven_support_at_twenty)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

/-- Four seed partitions remain with exactly six large exterior primes.
A unique large nonseed forces three large binary factors and two large eleven factors. -/
theorem core45_six_large_at_twenty_seed_cases {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 →
      (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
      (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
      (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
      (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) := by
  intro P T G m e B E N hCount hG
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPart, hBE, hBN, hEN⟩ :=
    large_seed_support_partition (fun p hp => (hP p (hGP hp)).1) hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  have hSize : G.card = B.card + E.card + N.card := by
    rw [← Finset.card_union_of_disjoint hBE, ← Finset.card_union_of_disjoint hBEN, ← hPart]
  have hBLo : 2 ≤ B.card := (core45_binary_support_at_twenty h hS hm4 he4 hb hCore hCount).2
    (show 3 ≤ G.card by omega)
  have hELo : 1 ≤ E.card := core45_six_large_eleven_support_at_twenty h hS hm4 he4 hb hCore hCount hG
  have hNLo : 1 ≤ N.card := Finset.card_pos.mpr (core45_nonseed_at_twenty h hS hm4 he4 hb hCore hCount).1
  by_cases hOne : N.card = 1
  · obtain ⟨hSProd, hm, _⟩ := core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG
    have hBNe : B.card ≠ 2 := core45_six_large_single_nonseed_binary_card_ne_two h hS hm4 he4 hb hCore
      hCount hG hOne hm hSProd
    have hENe : E.card ≠ 1 := fun hE =>
      core45_six_large_single_eleven_and_nonseed_impossible h hS hm4 he4 hb hCore hCount hG hE hOne
    exact Or.inl ⟨by omega, by omega, hOne⟩
  omega

#print axioms core45_six_large_at_twenty_seed_cases

end OMA.Erdos1052Z11Core45SixLargeSeedCases
