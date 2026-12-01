import Erdos1052Z11Core45ElevenSmallFactorThrough914
import Erdos1052Z11Core45SixLargeTwoNonseedTerminalBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45ShortElevenCofactor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11Core45ElevenSmallFactorThrough914
  (core45_eleven_small_factor_of_single_large_at_838_842_898_914)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedTerminalBound
  (elevenTerminalExponent eleven_normalized_successor_le_pow)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 14000
set_option maxHeartbeats 8500000

/-- One small seed factor removes at least 63 bits from the bound for
the successor of the large eleven factor in the four-exponent window. -/
theorem core45_short_eleven_seed_cofactor {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    E.card = 1 → (e = 838 ∨ e = 842 ∨ e = 898 ∨ e = 914) →
      ∀ y ∈ E, ∃ d : ℕ, 2 ^ 64 ≤ d ∧ d * y = Y ∧ y + 1 ≤ 2 ^ (elevenTerminalExponent e - 63) := by
  intro P T G e Y E hE hShort y hyE
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let U := S.filter (fun p => p ∣ Y)
  have hU : U.Nonempty :=
    core45_eleven_small_factor_of_single_large_at_838_842_898_914 h hS hm4 he4 hb hCore hE hShort
  obtain ⟨u, huU⟩ := hU
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hTP : T ⊆ P := Finset.sdiff_subset
  obtain ⟨huS, huY⟩ := Finset.mem_filter.mp huU
  obtain ⟨huT, huSmall⟩ := Finset.mem_filter.mp huS
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hyE
  obtain ⟨hyT, hyLarge⟩ := Finset.mem_filter.mp hyG
  have hyu : y ≠ u := by omega
  have hyP := (hP y (hTP hyT)).1
  have huP := (hP u (hTP huT)).1
  have huFloor : (2 : ℕ) ^ 64 ≤ u :=
    (by decide : (2 : ℕ) ^ 64 ≤ 25364273089539473407).trans
      (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP u (hTP huT) (Finset.mem_sdiff.mp huT).2).1
  obtain ⟨j, hFactor⟩ := Nat.Prime.dvd_mul_of_dvd_ne hyu hyP huP hyY huY
  change e % 4 = 2 at he4
  have hPowLo : (11 : ℕ) ^ 2 ≤ 11 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
  have hYPos : 0 < Y := Nat.div_pos (by omega) (by decide)
  have hj : 0 < j := Nat.pos_of_ne_zero (fun hZero => by simp [hFactor, hZero] at hYPos)
  let d := u * j
  have hdFloor : 2 ^ 64 ≤ d := huFloor.trans (Nat.le_mul_of_pos_right _ hj)
  have hdY : d * y = Y := by rw [hFactor]; dsimp only [d]; ac_rfl
  let L := elevenTerminalExponent e
  have hCap : Y + 1 ≤ 2 ^ L := eleven_normalized_successor_le_pow (by omega) (by omega)
  have hL : 63 ≤ L := by
    change 63 ≤ elevenTerminalExponent e
    rcases hShort with he | he | he | he <;> rw [he] <;> decide
  refine ⟨d, hdFloor, hdY, Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (by decide : (0 : ℕ) < 2) (n := 64))⟩
  calc
    (2 : ℕ) ^ 64 * (y + 1) ≤ d * (y + 1) := Nat.mul_le_mul_right _ hdFloor
    _ ≤ d * (2 * y) := Nat.mul_le_mul_left _ (by have := hyP.pos; omega)
    _ = 2 * Y := by rw [← hdY]; ac_rfl
    _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left _ (hCap.trans' (Nat.le_succ Y))
    _ = (2 : ℕ) ^ 64 * 2 ^ (L - 63) := by
      rw [← pow_add, show 64 + (L - 63) = L + 1 by omega, pow_succ, Nat.mul_comm]

#print axioms core45_short_eleven_seed_cofactor

end OMA.Erdos1052Z11Core45ShortElevenCofactor
