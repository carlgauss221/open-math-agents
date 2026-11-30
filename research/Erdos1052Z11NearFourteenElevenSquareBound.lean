import Erdos1052Z11ElevenSquareExteriorTail
import Erdos1052Z11NearFourteenElevenHalfCases
import Erdos1052Z11FarFourteenAbundanceClosure
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourteenElevenSquareBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11ElevenSquareExteriorTail (core45_eleven_square_tail)
open OMA.Erdos1052Z11NearFourteenTenSmallExteriors (near_fourteen_ten_small_exteriors)
open OMA.Erdos1052Z11NearFourteenElevenHalfCases (core45_fourteen_half_exponents)
open OMA.Erdos1052Z11LargeTailAbundanceGap (no_abundance_balance_of_large_tail)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private core_product_bound from Erdos1052Z11FarFourteenAbundanceClosure

set_option maxRecDepth 14000
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 5100

/-- A sufficiently large square half-index leaves too little abundance in
the four remaining exterior factors and the two seed weights. -/
theorem near_fourteen_eleven_square_index_lt {n b c k : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hk : k.Prime) (hSquare : n.factorization 11 / 2 = k ^ 2) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → k < 427 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let L : ℕ := 10 ^ 622
  change T.card ≤ 14 → _
  intro hCount
  by_contra! hkLo
  have hSquareLo : 427 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hkLo 2
  change e / 2 = k ^ 2 at hSquare
  have he382 : 382 ≤ e := by omega
  obtain ⟨U, hU, hCard, hSmall, hSum, hProd⟩ :=
    near_fourteen_ten_small_exteriors h hS hm4 he4 hb hCore hc hcD he382 hCount
  have hBlock : 122 * (10 ^ 265 * L) < 11 ^ (2 * k) :=
    (by decide +kernel : 122 * ((10 : ℕ) ^ 265 * L) < 11 ^ 854).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : 854 ≤ 2 * k))
  obtain ⟨hRest, hLarge⟩ :=
    core45_eleven_square_tail h hS hm4 he4 hb hCore he382 hk (by omega) hSquare
      (by decide +kernel : 0 < L) (by decide +kernel : L ≤ 10 ^ 700) hBlock
      hCount hU hCard hSmall hSum hProd
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hmPow : L ≤ 2 ^ m := (by decide +kernel : L ≤ 2 ^ 5006).trans
    (Nat.pow_le_pow_right Nat.zero_lt_two hmLo)
  have hePow : L ≤ 11 ^ e := (by decide +kernel : L ≤ 11 ^ 622).trans
    (Nat.pow_le_pow_right (by decide) (by omega : 622 ≤ e))
  let D := C ∪ U
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hDen : (∏ p ∈ D, p) ≤ 10 ^ 618 := by
    have hDisj : Disjoint C U := Finset.disjoint_left.mpr fun p hp hpU =>
      (Finset.mem_sdiff.mp (hU hpU)).2 hp
    change (∏ p ∈ C ∪ U, p) ≤ 10 ^ 618
    rw [Finset.prod_union hDisj, show (10 : ℕ) ^ 618 = 10 ^ 353 * 10 ^ 265 from pow_add 10 353 265]
    exact Nat.mul_le_mul (core_product_bound hb) hProd
  have hRestP : P \ D = T \ U := by
    ext p
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  exact no_abundance_balance_of_large_tail (fun p hp => (hP p hp).1.pos) hDP hDen
    (hRestP.symm ▸ hRest.le) (fun p hp => (hLarge p (hRestP ▸ hp)).le)
    hmPow hePow (by decide +kernel : 126 * (10 : ℕ) ^ 618 < L) (abundance_eq_of_balance hP E)

/-- The square branch of the eleven half-exponent has a bounded prime root. -/
theorem core45_fourteen_bounded_half_exponents {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let s := n.factorization 11 / 2
    T.card ≤ 14 → (∃ c ∈ closePrimes, c ∣ n) ∧ (padicValNat 2 n / 2).Prime ∧
      (s.Prime ∨ ∃ k : ℕ, k.Prime ∧ 191 ≤ k ∧ k ≤ 421 ∧ s = k ^ 2) := by
  dsimp only
  intro hCount
  obtain ⟨⟨c, hc, hcD⟩, hm, hEleven⟩ := core45_fourteen_half_exponents h hS hm4 he4 hb hCore hCount
  refine ⟨⟨c, hc, hcD⟩, hm, hEleven.imp_right ?_⟩
  rintro ⟨k, hk, hkLo, hSquare⟩
  have hkLt := near_fourteen_eleven_square_index_lt h hS hm4 he4 hb hCore hc hcD hk hSquare hCount
  have hkCap : k ≤ 421 := by
    by_contra! hBig
    have hMem : k ∈ Finset.Ico 422 427 := Finset.mem_Ico.mpr ⟨by omega, hkLt⟩
    exact (by decide +kernel : ∀ a ∈ Finset.Ico 422 427, ¬ a.Prime) k hMem hk
  exact ⟨k, hk, hkLo, hkCap, hSquare⟩

end OMA.Erdos1052Z11NearFourteenElevenSquareBound
