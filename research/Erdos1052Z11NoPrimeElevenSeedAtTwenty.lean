import Erdos1052Z11Core45SixLargeSeedCases

namespace OMA.Erdos1052Z11NoPrimeElevenSeedAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- Six large exteriors with one nonseed require two distinct large
divisors of the normalized eleven seed. -/
theorem core45_eleven_seed_not_prime_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → ¬ ((1 + 11 ^ e) / 122).Prime := by
  intro P T G m e N hCount hG hN hPrime
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  change Y.Prime at hPrime
  have hCases := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hE : E.card = 2 := by omega
  have hSub : E ⊆ ({Y} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpG, hpY⟩ := Finset.mem_filter.mp hp
    have hpBig : 10 ^ 45 < p := (Finset.mem_filter.mp hpG).2
    have hpNeOne : p ≠ 1 := ne_of_gt ((by decide : (1 : ℕ) ≤ 10 ^ 45).trans_lt hpBig)
    exact Finset.mem_singleton.mpr (((Nat.dvd_prime hPrime).mp hpY).resolve_left hpNeOne)
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_singleton, hE] at hCard
  omega

#print axioms core45_eleven_seed_not_prime_at_twenty

end OMA.Erdos1052Z11NoPrimeElevenSeedAtTwenty
