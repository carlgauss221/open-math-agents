import Erdos1052Z11NineFiveBinarySupplierAboveFloor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineCleanSophieTriple

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 12000

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieLowElevenFactor
  (divisor_prime_factors_of_prime_product low_eleven_prime_factor_of_sophie_residue)
open OMA.Erdos1052Z11NineSophieSecondWeightFactor (second_eleven_prime_factor_of_sophie_gap)
open OMA.Erdos1052Z11NineSophieExtendedResiduesForThree
  (sophie_three_half_index_avoids_raw_residue sophie_three_raw_second_weight_gap)
open OMA.Erdos1052Z11NineSophiePairBudget (core45_nine_free_small_product_cap)
open OMA.Erdos1052Z11FarBinarySuccessorProductsWithoutLarge (core45_binary_successor_cofactor_without_large)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private small_eleven_factor_cut from Erdos1052Z11NineFiveBinarySupplierAboveFloor

/-- The three factors of a clean Sophie block can be ordered with the two low eleven weights first. -/
theorem core45_nine_clean_sophie_block_triple {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (sign : Bool) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    let Q := if sign then plusBlock (m / 2) else minusBlock (m / 2)
    T.card ≤ 20 → G.card = 9 → 8314 ≤ m →
      (∀ p ∈ B, p ∣ Q → ∀ q ∈ G, ¬ q ∣ p + 1) → Q.primeFactors.card = 3 →
      ∃ a d f : ℕ, a ∈ B ∧ d ∈ B ∧ f ∈ B ∧ a ≠ d ∧ a ≠ f ∧ d ≠ f ∧ Q = a * d * f ∧
        padicValNat 11 (a + 1) ≤ 3 ∧ padicValNat 11 (d + 1) ≤ 498 ∧
        a ∈ Q.primeFactors ∧ d ∈ Q.primeFactors ∧ f ∈ Q.primeFactors := by
  intro P T G m X B Q hCount hNine hmLo hClean hCard
  let u := m / 2
  have hmHi := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).1
  change m ≤ (if G.card = 9 then 213670 else 394346) at hmHi
  rw [if_pos hNine] at hmHi
  change m % 4 = 2 at hm4
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huLo : 4157 ≤ u := by dsimp only [u]; omega
  have huHi : u ≤ 106835 := by dsimp only [u]; omega
  have huEnough : 2503 ≤ u := (by decide : 2503 ≤ 4157).trans huLo
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hIndex := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have hProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBP : B ⊆ P := (Finset.filter_subset _ _).trans hGP
  have hPrimes (p : ℕ) (hp : p ∈ B) : p.Prime :=
    Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hBP hp)))
  obtain ⟨hBlocks, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  have hDiv : Q ∣ ∏ p ∈ B, p := by
    rw [hProduct, ← hBlocks]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hNZ : Q ≠ 0 := by
    cases sign
    · exact (Nat.zero_lt_of_lt hMinus).ne'
    · exact (Nat.zero_lt_of_lt hPlus).ne'
  have hSmallResidue := sophie_three_half_index_avoids_raw_residue hIndex huLo huHi huOdd sign
  obtain ⟨p, hp, hpDiv, hpVal⟩ :=
    low_eleven_prime_factor_of_sophie_residue huOdd huEnough hProduct hPrimes sign hSmallResidue
  have hpQ : p ∣ Q := hpDiv
  obtain ⟨j, hj, D, hD, hpSucc⟩ :=
    core45_binary_successor_cofactor_without_large h hS hm4 he4 hb hCore hp (hClean p hp hpQ)
  have hDProd := core45_nine_free_small_product_cap h hS hm4 he4 hb hCore hCount hNine D hD
  have hJ : (11 : ℕ) ^ j ≤ 11 ^ 3 :=
    Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (hj.trans hpVal)
  have hpCut : p < 10 ^ 512 := calc
    _ ≤ p + 1 := Nat.le_succ _
    _ = 2 * 11 ^ j * ∏ x ∈ D, x := hpSucc
    _ ≤ 2 * 11 ^ 3 * 10 ^ 508 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hJ) hDProd
    _ < _ := small_eleven_factor_cut
  have hGap := sophie_three_raw_second_weight_gap huLo huHi huOdd sign
  obtain ⟨q, hq, hqDiv, hqp, hqVal⟩ :=
    second_eleven_prime_factor_of_sophie_gap huOdd huEnough hProduct hPrimes sign hp hpDiv hpCut hGap
  have hqQ : q ∣ Q := hqDiv
  have hpFactor : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hPrimes p hp, hpQ, hNZ⟩
  have hqFactor : q ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hPrimes q hq, hqQ, hNZ⟩
  obtain ⟨hSupport, hProd⟩ := divisor_prime_factors_of_prime_product hPrimes hDiv
  have hPair : ({p, q} : Finset ℕ) ⊆ Q.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨hpFactor, Finset.singleton_subset_iff.mpr hqFactor⟩
  have hpOut : p ∉ ({q} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hqp.symm
  have hPairCard : ({p, q} : Finset ℕ).card = 2 := by
    rw [Finset.card_insert_of_notMem hpOut, Finset.card_singleton]
  let W := Q.primeFactors \ ({p, q} : Finset ℕ)
  have hWCard : W.card = 1 := by
    dsimp only [W]
    rw [Finset.card_sdiff_of_subset hPair, hCard, hPairCard]
  obtain ⟨r, hW⟩ := Finset.card_eq_one.mp hWCard
  have hrW : r ∈ W := hW.symm ▸ Finset.mem_singleton_self r
  obtain ⟨hrFactor, hrOut⟩ := Finset.mem_sdiff.mp hrW
  have hpr : p ≠ r := fun hEq => hrOut (Finset.mem_insert.mpr (Or.inl hEq.symm))
  have hqr : q ≠ r := fun hEq =>
    hrOut (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hEq.symm)))
  have hTriple : Q = p * q * r := by
    calc
      _ = ∏ x ∈ Q.primeFactors, x := hProd.symm
      _ = (∏ x ∈ W, x) * ∏ x ∈ ({p, q} : Finset ℕ), x := (Finset.prod_sdiff hPair).symm
      _ = _ := by
        rw [hW, Finset.prod_singleton, Finset.prod_insert hpOut, Finset.prod_singleton]
        ac_rfl
  exact ⟨p, q, r, hp, hq, hSupport hrFactor, hqp.symm, hpr, hqr,
    hTriple, hpVal, hqVal, hpFactor, hqFactor, hrFactor⟩

#print axioms core45_nine_clean_sophie_block_triple

end OMA.Erdos1052Z11NineCleanSophieTriple
