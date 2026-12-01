import Erdos1052Z11BinaryHalf3041Obstruction
import Erdos1052Z11BinaryIndexSuccessor
import Erdos1052Z11CompositeSeedBlocksThrough1954
import Erdos1052Z11Core45SeedSmallOrders
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinarySeedRemainingObstructions

open OMA.Erdos1052Z11BinaryHalf3041Obstruction (core45_binary_half_ne_3041)
open OMA.Erdos1052Z11BinaryIndexSuccessor (core45_binary_not_dvd_of_small_successor)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedIndexDataThrough1954 (binaryHalvesThrough1954)
open private factor3041_prime from Erdos1052Z11BinaryHalf3041Obstruction
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private AdditionalBinaryRow additional_binary_rows from Erdos1052Z11CompositeSeedBlocksThrough1954
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 12000

theorem minus_block_successor_dvd_23041_at_3041 :
    (23041 : ℕ) ∣ minusBlock 3041 + 1 := by decide +kernel

theorem minus_block_successor_dvd_5009_at_5323 :
    (5009 : ℕ) ∣ minusBlock 5323 + 1 := by decide +kernel

theorem remaining_successor_witnesses_prime : Nat.Prime 23041 ∧ Nat.Prime 5009 :=
  ⟨by norm_num, by norm_num⟩

theorem remaining_successor_witnesses_outside_core :
    ∀ b ∈ partners, 23041 ∉ coreWith2179742219647188991 b ∧
      5009 ∉ coreWith2179742219647188991 b := by decide +kernel

/-- At half-index 5323, the known Fermat witness handles the plus block.
A prime minus block would force 5009 below the exterior floor. -/
theorem core45_binary_blocks_composite_at_5323 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hm : padicValNat 2 n = 2 * 5323) :
    ∃ A D : ℕ, A * D = (2 ^ (2 * 5323) + 1) / 5 ∧
      1 < A ∧ 1 < D ∧ ¬ A.Prime ∧ ¬ D.Prime := by
  have hRow : AdditionalBinaryRow 5323 :=
    additional_binary_rows (by decide +kernel : 5323 ∈ binaryHalvesThrough1954.drop 19)
  obtain ⟨hProduct, hPlus, hMinus, hCheck⟩ := hRow
  have hFermat : FermatCheck (plusBlock 5323) 3 (5323 + 2) := by
    rcases hCheck with ⟨_, hFermat⟩ | ⟨hBad, _⟩ | ⟨hFermat, _⟩
    · exact hFermat
    · omega
    · exact hFermat
  have hThree : (3 : ℕ) ≤ 10 ^ 361 := by decide +kernel
  have hPlusComposite := not_prime_of_fermat_check (by decide) (hThree.trans_lt hPlus) hFermat
  have hOne : (1 : ℕ) ≤ 10 ^ 361 := by decide +kernel
  refine ⟨plusBlock 5323, minusBlock 5323, hProduct, hOne.trans_lt hPlus,
    hOne.trans_lt hMinus, hPlusComposite, ?_⟩
  intro hPrime
  have hDvd : minusBlock 5323 ∣ (2 ^ (2 * 5323) + 1) / 5 := by
    rw [← hProduct]
    exact dvd_mul_left _ _
  have hFive : (5 : ℕ) ∣ 2 ^ (2 * 5323) + 1 := five_dvd_binary_seed (by decide +kernel)
  have hMinusLo : 11 < minusBlock 5323 :=
    (by decide +kernel : (11 : ℕ) ≤ 10 ^ 361).trans_lt hMinus
  have hIndex := core45_binary_not_dvd_of_small_successor h hS hm4 he4 hb hCore
    (j := 5323) (q := minusBlock 5323) (p := 5009)
    (by decide +kernel) hPrime (by omega) (by omega) (hDvd.trans (Nat.div_dvd_of_dvd hFive))
    remaining_successor_witnesses_prime.2 (by decide) (by decide) minus_block_successor_dvd_5009_at_5323
    (by decide) (remaining_successor_witnesses_outside_core b hb).2
  exact hIndex (by rw [hm]; decide +kernel)

/-- The known obstruction excludes half-index 3041. At 5323 both canonical
normalized blocks are composite under the balance hypotheses. -/
theorem core45_binary_blocks_composite_at_remaining_exception {n b s : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hm : padicValNat 2 n = 2 * s) (hs : s = 3041 ∨ s = 5323) :
    ∃ A D : ℕ, A * D = (2 ^ (2 * s) + 1) / 5 ∧
      1 < A ∧ 1 < D ∧ ¬ A.Prime ∧ ¬ D.Prime := by
  rcases hs with rfl | rfl
  · exact (core45_binary_half_ne_3041 h hS hm4 he4 hb hCore (by omega)).elim
  · exact core45_binary_blocks_composite_at_5323 h hS hm4 he4 hb hCore hm

#print axioms factor3041_prime
#print axioms core45_binary_half_ne_3041
#print axioms minus_block_successor_dvd_23041_at_3041
#print axioms minus_block_successor_dvd_5009_at_5323
#print axioms remaining_successor_witnesses_prime
#print axioms remaining_successor_witnesses_outside_core
#print axioms core45_binary_blocks_composite_at_5323
#print axioms core45_binary_blocks_composite_at_remaining_exception

end OMA.Erdos1052Z11BinarySeedRemainingObstructions
