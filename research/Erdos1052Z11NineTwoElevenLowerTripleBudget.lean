import Erdos1052Z11NineTwoElevenCleanTripleBudget
import Erdos1052Z11NineOneNonseedEarlyBlockData
import Erdos1052Z11NineSophieEarlyTripleCaps
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoElevenLowerTripleBudget

open scoped BigOperators
open OMA.Erdos1052Z11NineTwoElevenCleanTripleBudget (nineTwoElevenShortIndices)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (low_eleven_prime_factor_of_sophie_residue)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData (core45_nine_early_sophie_block_products)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private early_sophie_triple_of_margins from Erdos1052Z11NineSophieEarlyTripleCaps

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 12000

private def lowerTripleModuli (u : ℕ) : ℕ × ℕ :=
  if u = 2897 then (210, 419) else if u = 2971 then (215, 430) else (216, 432)

private def lowerTripleMarginCheck (u : ℕ) (sign : Bool) : Bool :=
  let R := if sign then sophiePlus u else sophieMinus u
  let L := (lowerTripleModuli u).1
  let J := (lowerTripleModuli u).2
  let C : ℕ := 2 ^ (if u = 2897 then 710 else 729)
  decide ((((2 : ℕ) ^ ((u + 1) / 2) % 14641 + (if sign then 1 else 14640)) ^ 2 + 1) % 14641
        ∉ ([2, 10, 14639, 14631] : List ℕ) ∧
    1 ≤ L ∧ 1 ≤ J ∧
    10 * 11 ^ 3 * C < R % 11 ^ L ∧
    R % 11 ^ J + 20 * 11 ^ (3 + L - 1) * C < 11 ^ J ∧
    40 * 11 ^ (3 + (L - 1) + (J - 1)) * C < (2 : ℕ) ^ (u - 1))

private theorem checked_lower_triple_margins :
    (nineTwoElevenShortIndices.filter (fun u => decide (2897 ≤ u ∧ u ≤ 3257))).all
      (fun u => lowerTripleMarginCheck u false && lowerTripleMarginCheck u true) = true := by
  decide +kernel

private theorem checked_lower_triple_margin {u : ℕ}
    (huIndex : u ∈ nineTwoElevenShortIndices) (huLo : 2897 ≤ u) (huHi : u ≤ 3257) (sign : Bool) :
    lowerTripleMarginCheck u sign = true := by
  have hMember : u ∈ nineTwoElevenShortIndices.filter (fun v => decide (2897 ≤ v ∧ v ≤ 3257)) :=
    List.mem_filter.mpr ⟨huIndex, decide_eq_true ⟨huLo, huHi⟩⟩
  have hBoth := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked_lower_triple_margins u hMember)
  cases sign
  · exact hBoth.1
  · exact hBoth.2

/-- A clean three-factor block uses more than 2^710 at half-index 2897
and more than 2^729 at the remaining indicated half-indices. -/
theorem core45_nine_two_eleven_lower_triple_cofactor_gt {n b : ℕ} {cf : ℕ → ℕ}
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
    T.card ≤ 20 → G.card = 9 → u ∈ nineTwoElevenShortIndices → 2897 ≤ u → u ≤ 3257 →
      F.card = 3 →
      (∀ p ∈ F, p + 1 = 2 * 11 ^ padicValNat 11 (p + 1) * cf p) →
      (2 : ℕ) ^ (if u = 2897 then 710 else 729) < ∏ p ∈ F, cf p := by
  intro P T G m u Q F hCount hNine huIndex huLo huHi hCard hClean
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
  have hCheck := checked_lower_triple_margin huIndex huLo huHi sign
  unfold lowerTripleMarginCheck at hCheck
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
  rw [hF, Finset.prod_insert hpOut, Finset.prod_pair hqr, ← Nat.mul_assoc]
  exact early_sophie_triple_of_margins
    (by omega) huOdd sign hProduct (hPos p hpF) (hPos q hqF) (hPos r hrF)
    (hClean p hpF) (hClean q hqF) (hClean r hrF) hpVal hL hJ ⟨hLower, hUpper⟩ hSize

#print axioms core45_nine_two_eleven_lower_triple_cofactor_gt

end OMA.Erdos1052Z11NineTwoElevenLowerTripleBudget
