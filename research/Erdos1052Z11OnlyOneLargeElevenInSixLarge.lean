import Erdos1052Z11SixLargeElevenCap10162
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11OnlyOneLargeElevenInSixLarge

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeSeedCountCases (core45_six_large_seed_count_cases)
open OMA.Erdos1052Z11SixLargeElevenCap10162 (core45_both_binary_seed_primes_supply)
open OMA.Erdos1052Z11TwoLargeNonseedDistinctSuppliers
  (core45_two_large_nonseeds_have_binary_and_eleven_suppliers)
open private further_binary_supplied_of_cover from Erdos1052Z11ThreeLargeNonseedElevenCap

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

/-- Exactly one exterior prime above the cutoff divides the normalized
eleven seed in the six-large exterior window. -/
theorem core45_only_one_large_eleven_at_most_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ n.factorization 11) / 122)
    T.card ≤ 18 → G.card ≤ 6 → E.card = 1 := by
  intro P T G E hCount hG
  let m := padicValNat 2 n
  let e := n.factorization 11
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  have hCases := core45_six_large_seed_count_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  rcases hCases with ⟨hBCard, _, hNCard⟩ | ⟨_, hECard, _⟩ | ⟨_, hECard, _⟩
  · obtain ⟨r, s, p, y, _, hNSet, hpB, hyE, _, _, _, hrDvd, hsDvd, _, _, _⟩ :=
      core45_two_large_nonseeds_have_binary_and_eleven_suppliers
        h hS hm4 he4 hb hCore hCount hG hNCard
    change N = {r, s} at hNSet
    change p ∈ B at hpB
    change y ∈ E at hyE
    have hrN : r ∈ N := by rw [hNSet]; exact Finset.mem_insert_self _ _
    have hsN : s ∈ N := by rw [hNSet]; simp
    have hAllB := core45_both_binary_seed_primes_supply h hS hm4 he4 hb hCore hCount hG hBCard
    obtain ⟨t, htN, htr, hts, _⟩ :=
      further_binary_supplied_of_cover h hS hm4 he4 hb hCore hBCard hpB hyE hrN hsN
        hrDvd hsDvd hAllB
    change t ∈ N at htN
    rw [hNSet] at htN
    simp only [Finset.mem_insert, Finset.mem_singleton] at htN
    exact (htN.elim htr hts).elim
  · exact hECard
  · exact hECard

#print axioms core45_only_one_large_eleven_at_most_six_large

end OMA.Erdos1052Z11OnlyOneLargeElevenInSixLarge
