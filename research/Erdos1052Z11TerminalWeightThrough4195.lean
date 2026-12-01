import Erdos1052Z11SeedProductsAt2446
import Erdos1052Z11OddPartLimitThrough4195
import Erdos1052Z11FarTinyExteriorAt2446
import Erdos1052Z11NearTinyExteriorAt2446
import Erdos1052Z11OddPartShapeThrough4e26
import Erdos1052Z11TerminalWindow

namespace OMA.Erdos1052Z11TerminalWeightThrough4195

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarTinyExteriorAt2446 (core45_far_exterior_mem_eight_through_4e26)
open OMA.Erdos1052Z11NearTinyExteriorAt2446 (core45_near_tiny_exterior_at_2446)
open OMA.Erdos1052Z11OddPartShapeThrough4e26 (core45_exterior_odd_part_shape_through_4e26)
open OMA.Erdos1052Z11TerminalWindow
  (terminalExteriorCatalog2446 terminalMultiplierBases2446 terminal_window_no_candidate_2446)
open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 oddPartLimit2446)
open OMA.Erdos1052Z11OddPartLimitThrough4195 (odd_part_limit_4185_through_4195)
open OMA.Erdos1052Z11ElevenTerminalOddPart (terminal_odd_part_le)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11SeedProductsAt2446 (core45_seed_products_at_2446)
open OMA.Erdos1052Z11NearOnlyOneSmallSeedAt2446 (core45_only_one_small_seed_at_2446)

set_option maxRecDepth 16000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 8000000

/-- The normalized seed and the successor of its unique large nonseed
supplier give the odd-part bound at any weight with a nonzero seed residue. -/
theorem core45_terminal_odd_part_at_2446 {n b r : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2446) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let w := padicValNat 2 (r + 1)
    T.card ≤ 20 → G.card = 6 → N = {r} → 0 < elevenSeed2446 % 2 ^ w →
      r ∈ T ∧ r.Prime ∧ r % 3 = 1 ∧
      ∃ y d q : ℕ, r < y ∧ r ∣ y + 1 ∧ elevenSeed2446 = y * d ∧ d % 14676 = 1 ∧
        r + 1 = 2 ^ w * q ∧ q ≤ oddPartLimit2446 w := by
  intro P T G m e N w hCount hG hrN hResidue
  have hOne : N.card = 1 := by rw [hrN, Finset.card_singleton]
  obtain ⟨_, r', y, d, hr'N, _, _, _, _, _, hProd, _, hdMod, hOrder, hLink, _⟩ :=
    core45_seed_products_at_2446 h hS hm4 he4 hb hCore he hCount hG hOne
  change N = {r'} at hr'N
  have hr' : r' = r := Finset.singleton_inj.mp (hr'N.symm.trans hrN)
  subst r'
  have hProduct : elevenSeed2446 = y * d := by simpa only [elevenSeed2446, he] using hProd
  have hrMember : r ∈ N := hrN.symm ▸ Finset.mem_singleton_self r
  have hrT : r ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hrMember).1).1
  have hrPrime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hrT).1))
  have hrMod := core45_exterior_mod_three h hS hm4 hb hCore r hrT
  let q := (r + 1) / 2 ^ w
  have hPowDvd : 2 ^ w ∣ r + 1 := pow_padicValNat_dvd
  have hrPow : r + 1 = 2 ^ w * q := by
    dsimp only [q]
    rw [Nat.mul_comm, Nat.div_mul_cancel hPowDvd]
  obtain ⟨k, hkEq⟩ := hLink
  have hkEq' : y + 1 = k * r := by simpa only [Nat.mul_comm] using hkEq
  have hkTwo : 2 ≤ k := by
    by_contra! hkSmall
    have hKr : k * r ≤ r := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right r (show k ≤ 1 by omega)
    omega
  have hQBound : q ≤ oddPartLimit2446 w := terminal_odd_part_le
    (Nat.pow_pos (by decide : 0 < (2 : ℕ))) hrPrime.two_le hkTwo hkEq' hProduct hrPow hResidue
  exact ⟨hrT, hrPrime, hrMod, y, d, q, hOrder, ⟨k, hkEq⟩, hProduct, hdMod, hrPow, hQBound⟩

private theorem core45_tiny_exterior_catalog {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    ∀ p ∈ T, p ≤ 4 * 10 ^ 26 → p ∈ terminalExteriorCatalog2446 := by
  intro P T p hp hSmall
  unfold terminalExteriorCatalog2446
  apply List.mem_filter.mpr
  refine ⟨?_, decide_eq_true hSmall⟩
  simp only [List.mem_append]
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    rcases core45_near_tiny_exterior_at_2446 h hS hm4 he4 hb hCore hc hcD hp hSmall with hEq | hpNear
    · have hcList : c ∈ ([25364273089539473407, 40509232342592651263] : List ℕ) := by
        simpa [closePrimes] using hc
      rw [hEq]
      tauto
    · tauto
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hNear ⟨c, hc, hcD⟩
    have hpFar := core45_far_exterior_mem_eight_through_4e26 h hS hm4 he4 hb hCore hAbsent p hp hSmall
    tauto

/-- At eleven exponent 2446 with six large exterior primes and one large prime
outside both seeds, the latter's successor has binary valuation at most 4184. -/
theorem core45_single_nonseed_weight_le_4184_at_2446 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2446) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ 4184 ∧
        m = W + 384 + padicValNat 2 (r + 1) ∧
        ((m = 5314 ∧ 746 ≤ W) ∨ (m = 5318 ∧ 750 ≤ W)) := by
  intro P T G S m e N W hCount hG hOne
  obtain ⟨_, _, _, _, _, _, r, hrN, hwHi, hmTotal, hmCases⟩ :=
    core45_only_one_small_seed_at_2446 h hS hm4 he4 hb hCore he hCount hG hOne
  let w := padicValNat 2 (r + 1)
  change N = {r} at hrN
  change w ≤ 4195 at hwHi
  change m = W + 384 + w at hmTotal
  change (m = 5314 ∧ 735 ≤ W ∧ 4067 ≤ w) ∨ (m = 5318 ∧ 739 ≤ W ∧ 4071 ≤ w) at hmCases
  have hwCut : w ≤ 4184 := by
    by_contra! hwHigh
    have hwLo : 4185 ≤ w := by omega
    obtain ⟨hResidue, hCutoff⟩ := odd_part_limit_4185_through_4195 hwLo hwHi
    obtain ⟨hrT, hrPrime, hrMod, y, d, q, hOrder, hLink, hProduct, hdMod, hrPow, hQBound⟩ :=
      core45_terminal_odd_part_at_2446 h hS hm4 he4 hb hCore he hCount hG hrN hResidue
    obtain ⟨j, A, hj, hA, hShape⟩ := core45_exterior_odd_part_shape_through_4e26
      h hS hm4 he4 hb hCore hrT hrPow (hQBound.trans hCutoff)
    have hBase : A ∈ terminalMultiplierBases2446 := by
      unfold terminalMultiplierBases2446
      apply List.mem_append.mpr
      exact hA.imp id (fun ⟨hAT, hSmall⟩ => core45_tiny_exterior_catalog h hS hm4 he4 hb hCore A hAT hSmall)
    have hrEq : r = 2 ^ w * (11 ^ j * A) - 1 := by rw [← hShape, ← hrPow, Nat.add_sub_cancel]
    rw [hShape] at hQBound
    exact terminal_window_no_candidate_2446 hwLo hwHi hj hBase hQBound hrEq hrPrime hrMod
      hOrder hLink hProduct hdMod
  refine ⟨r, hrN, hwCut, hmTotal, ?_⟩
  rcases hmCases with ⟨hm, _, _⟩ | ⟨hm, _, _⟩
  · exact Or.inl ⟨hm, by omega⟩
  · exact Or.inr ⟨hm, by omega⟩

#print axioms core45_terminal_odd_part_at_2446
#print axioms core45_single_nonseed_weight_le_4184_at_2446

end OMA.Erdos1052Z11TerminalWeightThrough4195
