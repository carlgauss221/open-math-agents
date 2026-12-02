import Erdos1052Z11NineSophieExtendedResiduesForThree
import Erdos1052Z11NineSophieLowElevenFactor
import Erdos1052Z11NearNormalizedSophieBlocks
import Erdos1052Z11NineTenLargeBinaryCapsAllEleven
import Erdos1052Z11FarNineBinaryRemainingWindow
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineOppositePairLowEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieExtendedResiduesForThree (sophie_three_half_index_avoids_raw_residue)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (low_eleven_prime_factor_of_sophie_residue)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

/-- One of the two primes in a Sophie block has successor eleven weight at most three. -/
theorem core45_nine_sophie_pair_low_eleven_weight {n b x q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (sign : Bool) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let u := m / 2
    let Q := if sign then plusBlock u else minusBlock u
    T.card ≤ 20 → G.card = 9 → 8314 ≤ m → Q.primeFactors = {x, q} →
      padicValNat 11 (x + 1) ≤ 3 ∨ padicValNat 11 (q + 1) ≤ 3 := by
  intro P T G m u Q hCount hNine hmLo hPair
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  change m % 4 = 2 at hm4
  have hmHi := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).1
  change m ≤ (if G.card = 9 then 213670 else 394346) at hmHi
  rw [if_pos hNine] at hmHi
  have huLo : 4157 ≤ u := by dsimp only [u]; omega
  have huHi : u ≤ 106835 := by dsimp only [u]; omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huEnough : 2503 ≤ u := by omega
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hBP : B ⊆ P :=
    (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hPrimes (p : ℕ) (hp : p ∈ B) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hBP hp)))
  obtain ⟨_, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  have hQPos : 0 < Q := by
    cases sign
    · exact Nat.zero_lt_of_lt hMinus
    · exact Nat.zero_lt_of_lt hPlus
  have hIndex := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have hLowResidue := sophie_three_half_index_avoids_raw_residue hIndex huLo huHi huOdd sign
  obtain ⟨p, hpB, hpDvd, hpLow⟩ :=
    low_eleven_prime_factor_of_sophie_residue huOdd huEnough hProduct hPrimes sign hLowResidue
  have hpQ : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hPrimes p hpB, hpDvd, hQPos.ne'⟩
  rw [hPair] at hpQ
  rcases Finset.mem_insert.mp hpQ with hpx | hpq
  · exact Or.inl (hpx ▸ hpLow)
  · exact Or.inr ((Finset.mem_singleton.mp hpq) ▸ hpLow)

#print axioms core45_nine_sophie_pair_low_eleven_weight

end OMA.Erdos1052Z11NineOppositePairLowEleven
