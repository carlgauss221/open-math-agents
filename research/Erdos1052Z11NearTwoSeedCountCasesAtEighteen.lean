import Erdos1052Z11NearSingleNonseedElevenCofactor
import Erdos1052Z11NearSingleNonseedElevenResidue
import Erdos1052Z11NearElevenHalfIndexOfSingleFactor
import Erdos1052Z11NearElevenHalfPrimeAtEighteen

namespace OMA.Erdos1052Z11NearTwoSeedCountCasesAtEighteen

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSingleNonseedElevenCofactor (core45_near_single_nonseed_eleven_cofactor)
open OMA.Erdos1052Z11NearSingleNonseedElevenResidue (near_eleven_residue_excludes_small_positive_cofactor)
open OMA.Erdos1052Z11NearElevenHalfIndexOfSingleFactor (core45_near_eleven_half_index_of_single_factor)
open OMA.Erdos1052Z11NearFourLargeBinaryFactors (core45_near_four_large_binary_factors_at_eighteen)
open OMA.Erdos1052Z11NearElevenHalfPrimeAtEighteen (core45_near_eleven_half_prime_at_eighteen)

/-- The sole nonseed at this count cannot accompany a sole eleven factor. -/
theorem core45_near_one_nonseed_excludes_one_eleven_factor {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → N.card = 1 → E.card ≠ 1 := by
  intro P T G m e E N hCount hN hE
  obtain ⟨A, hPos, hBound, hDvd⟩ :=
    core45_near_single_nonseed_eleven_cofactor h hS hm4 he4 hb hCore hc hcD hCount hN hE
  have hIndex := core45_near_eleven_half_index_of_single_factor h hS hm4 he4 hb hCore hc hcD hCount hE
  change e % 4 = 2 at he4
  have he : 2 * (e / 2) = e := by omega
  exact near_eleven_residue_excludes_small_positive_cofactor hIndex hPos hBound (by rwa [he])

/-- The two possible partitions of the seven large exterior primes have
four binary factors, and the eleven half-index is prime in both. -/
theorem core45_near_two_seed_count_cases_at_eighteen {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → B.card = 4 ∧ (e / 2).Prime ∧
      ((N.card = 1 ∧ E.card = 2) ∨ (N.card = 2 ∧ E.card = 1)) := by
  intro P T G m e B E N hCount
  obtain ⟨_, hNLo, hNHi, hN2, hN1⟩ :=
    core45_near_four_large_binary_factors_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  change 1 ≤ N.card at hNLo
  change N.card ≤ 2 at hNHi
  have ht := (core45_near_eleven_half_prime_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount).1
  rcases (show N.card = 1 ∨ N.card = 2 by omega) with hOne | hTwo
  · rcases hN1 hOne with ⟨hB, hE⟩ | ⟨_, hE⟩
    · exact ⟨hB, ht, Or.inl ⟨hOne, hE⟩⟩
    · exact ((core45_near_one_nonseed_excludes_one_eleven_factor h hS hm4 he4 hb hCore hc hcD
        hCount hOne) hE).elim
  · obtain ⟨hB, hE⟩ := hN2 hTwo
    exact ⟨hB, ht, Or.inr ⟨hTwo, hE⟩⟩

#print axioms core45_near_one_nonseed_excludes_one_eleven_factor
#print axioms core45_near_two_seed_count_cases_at_eighteen

end OMA.Erdos1052Z11NearTwoSeedCountCasesAtEighteen
