import Erdos1052Z11SingleNonseedWeightCut2974AtTwenty
import Erdos1052Z11ElevenTerminalOddPart
import Erdos1052Z11LargeNonseedOddPartShape2974
import Erdos1052Z11TerminalWindow2974
import Erdos1052Z11NoExceptionalTerminal2974

namespace OMA.Erdos1052Z11TerminalWeightThrough5109At2974

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleNonseedWeightCut2974AtTwenty
  (elevenSeed2974 core45_single_nonseed_2974_weight_le_5142_at_twenty)
open OMA.Erdos1052Z11ElevenTerminalOddPart (terminal_odd_part_le)
open OMA.Erdos1052Z11OddPartBounds2974 (oddPartLimit2974 odd_part_limit_at_2974)
open OMA.Erdos1052Z11LargeNonseedOddPartShape2974 (core45_large_nonseed_odd_part_shape_at_2974)
open OMA.Erdos1052Z11TerminalWindow2974 (terminal_window_2974)
open OMA.Erdos1052Z11NoExceptionalTerminal2974 (no_exceptional_terminal_at_2974)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- At eleven exponent 2974, the unique large prime outside both seeds has
successor valuation at most 5109 when there are at most twenty exteriors. -/
theorem core45_single_nonseed_2974_weight_le_5109_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2974) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → N.card = 1 → ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ 5109 := by
  intro P T G m e N hCount hOne
  obtain ⟨r, hrOnly, hrHi, y, _, d, hOrder, hLink, hProduct, hdMod⟩ :=
    core45_single_nonseed_2974_weight_le_5142_at_twenty h hS hm4 he4 hb hCore he hCount hOne
  change N = {r} at hrOnly
  refine ⟨r, hrOnly, ?_⟩
  let w := padicValNat 2 (r + 1)
  change w ≤ 5142 at hrHi
  change w ≤ 5109
  by_contra! hwLarge
  have hwLo : 5110 ≤ w := by omega
  have hrN : r ∈ N := hrOnly.symm ▸ Finset.mem_singleton_self r
  have hrT : r ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hrN).1).1
  have hrPrime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hrT).1))
  have hrMod := core45_exterior_mod_three h hS hm4 hb hCore r hrT
  let q := (r + 1) / 2 ^ w
  have hrPow : r + 1 = 2 ^ w * q := by
    dsimp only [q]
    rw [Nat.mul_comm, Nat.div_mul_cancel (show 2 ^ w ∣ r + 1 from pow_padicValNat_dvd)]
  have hLinkWitness := hLink
  obtain ⟨k, hkEq⟩ := hLinkWitness
  have hkEq' : y + 1 = k * r := by simpa only [Nat.mul_comm] using hkEq
  have hk : 2 ≤ k := by
    by_contra! hSmall
    have hKr : k * r ≤ r := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right r (show k ≤ 1 by omega)
    omega
  obtain ⟨hResidue, hCap⟩ := odd_part_limit_at_2974 hwLo hrHi
  have hQBound : q ≤ oddPartLimit2974 w := terminal_odd_part_le
    (Nat.pow_pos (by decide : 0 < (2 : ℕ))) hrPrime.two_le hk hkEq' hProduct hrPow hResidue
  obtain ⟨j, A, hj, hA, hShape⟩ := core45_large_nonseed_odd_part_shape_at_2974
    h hS hm4 he4 hb hCore hrT hrPow (hQBound.trans hCap)
  have hrEq : r = 2 ^ w * (11 ^ j * A) - 1 := by
    rw [← hShape, ← hrPow, Nat.add_sub_cancel]
  rw [hShape] at hQBound
  obtain ⟨hwEq, hOddPart⟩ := terminal_window_2974 hwLo hrHi hj hA hQBound hrEq
    hrPrime hrMod hOrder hLink hProduct hdMod
  have hrExceptional : r + 1 = 2 ^ 5111 * 14641 := by
    calc
      r + 1 = 2 ^ w * (11 ^ j * A) := hrPow.trans (congrArg (2 ^ w * ·) hShape)
      _ = 2 ^ 5111 * 14641 := by rw [hwEq, hOddPart]
  exact no_exceptional_terminal_at_2974 hrExceptional hrPrime hOrder hLink hProduct hdMod

#print axioms core45_single_nonseed_2974_weight_le_5109_at_twenty

end OMA.Erdos1052Z11TerminalWeightThrough5109At2974
