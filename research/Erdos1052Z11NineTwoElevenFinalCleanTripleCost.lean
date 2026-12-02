import Erdos1052Z11NineOneNonseedEarlyBlockData
import Erdos1052Z11NineSophieCleanTripleArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoElevenFinalCleanTripleCost

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (low_eleven_prime_factor_of_sophie_residue)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData (core45_nine_early_sophie_block_products)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open OMA.Erdos1052Z11NineSophieCleanTripleArithmetic (clean_sophie_triple_exceeds_cofactor_cap)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 12000

/-- The cofactor threshold for each of the three remaining binary half-indices. -/
def finalCleanTripleCost (u : ℕ) : ℕ :=
  if u = 2657 then 3 * 2 ^ 647 else if u = 2659 then 3 * 2 ^ 648 else 6 * 2 ^ 658

private def finalTripleModuli (u : ℕ) : ℕ × ℕ :=
  if u = 2657 then (192, 385) else if u = 2659 then (193, 385) else (195, 390)

private def finalTripleMarginCheck (u : ℕ) (sign : Bool) : Bool :=
  let R := 5 * (if sign then plusBlock u else minusBlock u)
  let L := (finalTripleModuli u).1
  let J := (finalTripleModuli u).2
  let C := finalCleanTripleCost u
  decide ((((2 : ℕ) ^ ((u + 1) / 2) % 14641 + (if sign then 1 else 14640)) ^ 2 + 1) % 14641
        ∉ ([2, 10, 14639, 14631] : List ℕ) ∧
    1 ≤ L ∧ 1 ≤ J ∧
    10 * 11 ^ 3 * C < R % 11 ^ L ∧
    R % 11 ^ J + 20 * 11 ^ (3 + L - 1) * C < 11 ^ J ∧
    40 * 11 ^ (3 + (L - 1) + (J - 1)) * C < R)

private theorem checked_final_triple_margins :
    ([2657, 2659, 2699] : List ℕ).all
      (fun u => finalTripleMarginCheck u false && finalTripleMarginCheck u true) = true := by
  decide +kernel

private theorem checked_final_triple_margin {u : ℕ}
    (huCases : u = 2657 ∨ u = 2659 ∨ u = 2699) (sign : Bool) :
    finalTripleMarginCheck u sign = true := by
  have hMember : u ∈ ([2657, 2659, 2699] : List ℕ) := by
    rcases huCases with rfl | rfl | rfl <;> decide
  have hBoth := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked_final_triple_margins u hMember)
  cases sign
  · exact hBoth.1
  · exact hBoth.2

/-- Scaling a clean three-factor block by five certifies the cofactor
threshold at each remaining half-index. -/
theorem core45_nine_two_eleven_final_clean_triple_cost {n b : ℕ} {cf : ℕ → ℕ}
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
    let F := Q.primeFactors
    T.card ≤ 20 → G.card = 9 → (u = 2657 ∨ u = 2659 ∨ u = 2699) →
      F.card = 3 →
      (∀ p ∈ F, p + 1 = 2 * 11 ^ padicValNat 11 (p + 1) * cf p) →
      finalCleanTripleCost u < ∏ p ∈ F, cf p := by
  intro P T G m u Q F hCount hNine huCases hCard hClean
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  change m % 4 = 2 at hm4
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huEnough : 2503 ≤ u := by omega
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hBProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimes (p : ℕ) (hp : p ∈ B) : p.Prime :=
    Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hGP (hBG hp))))
  have hCheck := checked_final_triple_margin huCases sign
  unfold finalTripleMarginCheck at hCheck
  obtain ⟨hResidue, hL, hJ, hLower, hUpper, hSize⟩ := of_decide_eq_true hCheck
  obtain ⟨p, hpB, hpDiv, hpVal⟩ :=
    low_eleven_prime_factor_of_sophie_residue huOdd huEnough hBProduct hPrimes sign hResidue
  obtain ⟨_, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  have hQNZ : Q ≠ 0 := by
    cases sign
    · exact (Nat.zero_lt_of_lt hMinus).ne'
    · exact (Nat.zero_lt_of_lt hPlus).ne'
  have hpF : p ∈ F := Nat.mem_primeFactors.mpr ⟨hPrimes p hpB, hpDiv, hQNZ⟩
  have hEraseCard : (F.erase p).card = 2 := by rw [Finset.card_erase_of_mem hpF, hCard]
  obtain ⟨q, r, hqr, hErase⟩ := Finset.card_eq_two.mp hEraseCard
  have hqE : q ∈ F.erase p := hErase.symm ▸ Finset.mem_insert_self _ _
  have hrE : r ∈ F.erase p := hErase.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r)
  obtain ⟨hqp, hqF⟩ := Finset.mem_erase.mp hqE
  obtain ⟨hrp, hrF⟩ := Finset.mem_erase.mp hrE
  have hF : F = {p, q, r} := by rw [← Finset.insert_erase hpF, hErase]
  have hpOut : p ∉ ({q, r} : Finset ℕ) := by simp [hqp.symm, hrp.symm]
  obtain ⟨_, _, hProdPlus, hProdMinus⟩ :=
    core45_nine_early_sophie_block_products h hS hm4 he4 hb hCore hCount hNine huEnough
  have hFProduct : (∏ v ∈ F, v) = Q := by
    cases sign
    · exact hProdMinus
    · exact hProdPlus
  have hProduct : Q = p * q * r := by
    rw [← hFProduct, hF, Finset.prod_insert hpOut, Finset.prod_pair hqr, Nat.mul_assoc]
  have hPos (v : ℕ) (hv : v ∈ F) : 0 < v := (Nat.prime_of_mem_primeFactors hv).pos
  have hScale : 5 * Q = 5 * p * q * r := by
    rw [hProduct]
    ring
  rw [hF, Finset.prod_insert hpOut, Finset.prod_pair hqr, ← Nat.mul_assoc]
  exact clean_sophie_triple_exceeds_cofactor_cap (Or.inr rfl) hScale
    (hPos p hpF) (hPos q hqF) (hPos r hrF) (hClean p hpF) (hClean q hqF) (hClean r hrF)
    hpVal hL hJ hLower hUpper hSize

#print axioms core45_nine_two_eleven_final_clean_triple_cost

end OMA.Erdos1052Z11NineTwoElevenFinalCleanTripleCost
