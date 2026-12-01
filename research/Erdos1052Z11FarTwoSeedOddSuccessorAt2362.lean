import Erdos1052Z11FarTwoSeedBinaryWeightAt2362
import Erdos1052Z11OddPartRefinedBoundsAt2362
import Erdos1052Z11ExteriorSuccessorOddSupport
import Erdos1052Z11TerminalCofactorAt2362

namespace OMA.Erdos1052Z11FarTwoSeedOddSuccessorAt2362

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarTwoSeedBinaryWeightAt2362 (core45_far_two_small_seed_binary_weight_at_2362)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)
open OMA.Erdos1052Z11OddPartRefinedBoundsAt2362
  (odd_part_refined_bounds_at_2362 odd_part_lt_floor_cube_at_2362
    odd_part_lt_small_cap_at_2362 odd_part_lt_floor_square_at_2362)
open OMA.Erdos1052Z11ExteriorSuccessorOddSupport
  (core45_far_odd_support_card_le large_prime_odd_support_card_le)
open OMA.Erdos1052Z11ElevenTerminalOddPart (terminal_odd_part_le)
open OMA.Erdos1052Z11TerminalCofactorAt2362 (eleven_terminal_cofactor_at_2362)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 9000

/-- In the distant two-small-seed case, the odd part of the exceptional
large prime's successor has at most three exterior prime factors. The
residue of the eleven seed gives tighter caps in higher weight ranges. -/
theorem core45_far_two_seed_odd_successor_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → K.card = 2 →
      ∃ r q, N = {r} ∧
        let w := padicValNat 2 (r + 1)
        let D := T.filter (fun p => p ∣ q)
        let L := G.filter (fun p => p ∣ q)
        r + 1 = 2 ^ w * q ∧ 3955 ≤ w ∧ w ≤ 4086 ∧
          (m / 2 = 2659 → 3959 ≤ w) ∧ q < 2 * 10 ^ 77 ∧
          D.card ≤ 3 ∧ L.card ≤ 1 ∧
          (3986 ≤ w → D.card ≤ 2) ∧ (4009 ≤ w → L.card = 0) ∧
          (4018 ≤ w → D.card ≤ 1) ∧
          ∃ y ∈ G, r < y ∧ r ∣ y + 1 ∧ y ∣ Y ∧
            (2 ^ (4083 - w) ≤ q →
              let d := r - Y % r
              d < r ∧ Y = y * d ∧ ∀ p : ℕ, p.Prime → p ∣ Y → p ≠ y → p < r) := by
  intro P T G S m e N X Y K hCount hG hOne hK
  obtain ⟨r, hrN, hrLo, hrHi, hr2659, y, hyG, hry, hrDvd, hyY⟩ :=
    core45_far_two_small_seed_binary_weight_at_2362 h hS hm4 he4 hb hCore hAbsent
      he hCount hG hOne hK
  change N = {r} at hrN
  let w := padicValNat 2 (r + 1)
  change 3955 ≤ w at hrLo
  change w ≤ 4086 at hrHi
  obtain ⟨q, hq⟩ : (2 : ℕ) ^ w ∣ r + 1 := pow_padicValNat_dvd
  let D := T.filter (fun p => p ∣ q)
  let L := G.filter (fun p => p ∣ q)
  have hYEq : Y = elevenSeed2362 := by
    change (1 + 11 ^ n.factorization 11) / 122 = (1 + 11 ^ (2362 : ℕ)) / 122
    rw [he]
  have hyDvd : y ∣ elevenSeed2362 := hYEq ▸ hyY
  have hyDvdFac := hyDvd
  have hrDvdFac := hrDvd
  obtain ⟨d, hd⟩ := hyDvdFac
  obtain ⟨k, hkEq⟩ := hrDvdFac
  rw [Nat.mul_comm] at hkEq
  have hrMem : r ∈ N := by rw [hrN]; exact Finset.mem_singleton_self r
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrMem
  have hrTwo : 2 ≤ r :=
    (by decide : (2 : ℕ) ≤ 10 ^ 45).trans (Finset.mem_filter.mp hrG).2.le
  have hk : 2 ≤ k := by
    by_contra! hSmall
    interval_cases k
    · simp at hkEq
    · simp at hkEq
      omega
  obtain ⟨hResidue, hLimit, hExteriorCap, hLargeCap⟩ :=
    odd_part_refined_bounds_at_2362 hrLo hrHi
  have hOdd : q ≤ oddPartLimit2362 w :=
    terminal_odd_part_le (Nat.pow_pos (by decide)) hrTwo hk hkEq hd hq hResidue
  have hPrime (p : ℕ) (hpT : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1))
  have hDCard {j : ℕ} (hQ : q < 58922351164924629223 ^ (j + 1)) : D.card ≤ j :=
    core45_far_odd_support_card_le h hS hm4 he4 hb hCore hAbsent hq hQ
  have hLCard {j : ℕ} (hQ : q < (10 ^ 45) ^ (j + 1)) : L.card ≤ j :=
    large_prime_odd_support_card_le hPrime hq hQ
  have hFarFloor : (58900000000000000000 : ℕ) ≤ 58922351164924629223 := by decide
  have hDThree : D.card ≤ 3 := hDCard ((hOdd.trans_lt hExteriorCap).trans_le
    (Nat.pow_le_pow_left hFarFloor 4))
  have hLOne : L.card ≤ 1 := hLCard (hOdd.trans_lt hLargeCap)
  have hDTwo (hW : 3986 ≤ w) : D.card ≤ 2 := hDCard
    ((hOdd.trans_lt (odd_part_lt_floor_cube_at_2362 hW hrHi)).trans_le
      (Nat.pow_le_pow_left hFarFloor 3))
  have hLZero (hW : 4009 ≤ w) : L.card = 0 := by
    have hBound : L.card ≤ 0 := hLCard (by
      simpa only [Nat.zero_add, pow_one] using
        hOdd.trans_lt (odd_part_lt_small_cap_at_2362 hW hrHi))
    omega
  have hDOne (hW : 4018 ≤ w) : D.card ≤ 1 := hDCard
    ((hOdd.trans_lt (odd_part_lt_floor_square_at_2362 hW hrHi)).trans_le
      (Nat.pow_le_pow_left hFarFloor 2))
  refine ⟨r, q, hrN, hq, hrLo, hrHi, hr2659, hOdd.trans_lt hLimit, hDThree, hLOne,
    hDTwo, hLZero, hDOne, y, hyG, hry, hrDvd, hyY, fun hQ => ?_⟩
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    change 122 ∣ 1 + 11 ^ n.factorization 11
    rw [he]
    decide +kernel
  have hrNot : ¬ r ∣ elevenSeed2362 := fun hrSeed =>
    (Finset.mem_filter.mp hrMem).2.2 ((hYEq.symm ▸ hrSeed : r ∣ Y).trans (Nat.div_dvd_of_dvd h122))
  have hyPrime : y.Prime := hPrime y (Finset.mem_of_mem_filter _ hyG)
  rw [hYEq]
  exact eleven_terminal_cofactor_at_2362 hq hQ hrNot hry hyPrime hrDvd hyDvd

#print axioms core45_far_two_seed_odd_successor_at_2362

end OMA.Erdos1052Z11FarTwoSeedOddSuccessorAt2362
