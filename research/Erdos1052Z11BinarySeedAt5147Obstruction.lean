import Erdos1052Z11CompositeSeedBlocksThrough1954
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinarySeedAt5147Obstruction

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SeedIndexDataThrough1954 (binaryHalvesThrough1954)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private AdditionalBinaryRow additional_binary_rows from Erdos1052Z11CompositeSeedBlocksThrough1954
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294
open private mem_of_prime_dvd_prime_product from Erdos1052Z11ExteriorSeedQuotients
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 12000

private theorem minus_block_successor_dvd_3023 :
    (3023 : ℕ) ∣ minusBlock 5147 + 1 := by
  decide +kernel

/-- The smaller Sophie Germain factor at half-index 5147 would force
3023 into the simple support if it were prime. -/
theorem core45_binary_blocks_composite_at_5147 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hm : padicValNat 2 n = 2 * 5147) :
    ∃ A D : ℕ, A * D = (2 ^ (2 * 5147) + 1) / 5 ∧
      1 < A ∧ 1 < D ∧ ¬ A.Prime ∧ ¬ D.Prime := by
  have hRow : AdditionalBinaryRow 5147 :=
    additional_binary_rows (by decide +kernel : 5147 ∈ binaryHalvesThrough1954.drop 19)
  obtain ⟨hProduct, hPlus, hMinus, hCheck⟩ := hRow
  have hFermat : FermatCheck (plusBlock 5147) 3 (5147 + 2) := by
    rcases hCheck with ⟨_, hFermat⟩ | ⟨hBad, _⟩ | ⟨hFermat, _⟩
    · exact hFermat
    · omega
    · exact hFermat
  have hThree : (3 : ℕ) ≤ 10 ^ 361 := by decide +kernel
  have hPlusComposite := not_prime_of_fermat_check (by decide) (hThree.trans_lt hPlus) hFermat
  have hOne : (1 : ℕ) ≤ 10 ^ 361 := by decide +kernel
  refine ⟨plusBlock 5147, minusBlock 5147, hProduct, hOne.trans_lt hPlus,
    hOne.trans_lt hMinus, hPlusComposite, ?_⟩
  intro hPrime
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hDvd : minusBlock 5147 ∣ X := by
    dsimp only [X]
    rw [hm, ← hProduct]
    exact dvd_mul_left _ _
  have hXT : X ∣ ∏ p ∈ T, p :=
    (dvd_mul_right X Y).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hBlockP :=
    (Finset.mem_sdiff.mp (mem_of_prime_dvd_prime_product hT hPrime (hDvd.trans hXT))).1
  have hClosure := (facts hP (supported_eleven (e := n.factorization 11)) E).1
  have h3023 := hClosure 3023 (by norm_num) (by decide) (by decide)
    (minusBlock 5147) hBlockP minus_block_successor_dvd_3023
  have hOut : ∀ b ∈ partners, 3023 ∉ coreWith2179742219647188991 b := by decide +kernel
  have hFloor := (floor_and_cases_of_balance hP E hm4 he4 hb hCoreP 3023 h3023 (hOut b hb)).1
  exact (by decide : ¬ (25364273089539473407 : ℕ) ≤ 3023) hFloor

#print axioms core45_binary_blocks_composite_at_5147

end OMA.Erdos1052Z11BinarySeedAt5147Obstruction
