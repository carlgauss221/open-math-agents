import Erdos1052Z11Core45ElevenSmallFactorThrough914
import Erdos1052Z11CompositeSeedBlocksThrough1294
import Erdos1052Z11ElevenSupplierArithmetic1214And1294
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45ElevenSupplierAt1214And1294

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11Core45ElevenSmallFactorThrough914
  (core45_eleven_small_factor_of_single_large_of_not_prime)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1294 (eleven_seed_composite_through_1294)
open OMA.Erdos1052Z11ElevenSupplierArithmetic1214And1294
  (middleElevenDirectWeightCutoff middle_eleven_successor_weight_impossible)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 5000

/-- Binary exponent for the successor of the unique large eleven factor
in the two-exponent window. -/
def middleElevenSupplierSizeExponent (e : ℕ) : ℕ :=
  if e = 1214 then 4129 else 4406

/-- Compositeness of the normalized seed gives another factor of size
at least `2 ^ 64`, and bounds the large factor's successor. -/
theorem core45_eleven_cofactor_at_1214_or_1294 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 1214 ∨ n.factorization 11 = 1294) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    E.card = 1 → ∀ y ∈ E, ∃ d : ℕ, 2 ^ 64 ≤ d ∧ d * y = Y ∧ y + 1 ≤ 2 ^ middleElevenSupplierSizeExponent (n.factorization 11) := by
  intro P T G Y E hE y hyE
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let U := S.filter (fun p => p ∣ Y)
  have hYData : 1 < Y ∧ ¬Y.Prime := eleven_seed_composite_through_1294 (Or.inr he)
  have hU : U.Nonempty :=
    core45_eleven_small_factor_of_single_large_of_not_prime h hS hm4 he4 hb hCore
      hE hYData.2
  obtain ⟨u, huU⟩ := hU
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hTP : T ⊆ P := Finset.sdiff_subset
  obtain ⟨huS, huY⟩ := Finset.mem_filter.mp huU
  obtain ⟨huT, huSmall⟩ := Finset.mem_filter.mp huS
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hyE
  obtain ⟨hyT, hyLarge⟩ := Finset.mem_filter.mp hyG
  have hyu : y ≠ u := by omega
  have hyPrime := (hP y (hTP hyT)).1
  have huPrime := (hP u (hTP huT)).1
  have huFloor : (2 : ℕ) ^ 64 ≤ u :=
    (by decide : (2 : ℕ) ^ 64 ≤ 25364273089539473407).trans
      (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP u (hTP huT)
        (Finset.mem_sdiff.mp huT).2).1
  obtain ⟨j, hFactor⟩ := Nat.Prime.dvd_mul_of_dvd_ne hyu hyPrime huPrime hyY huY
  have hj : 0 < j := Nat.pos_of_ne_zero (fun hZero => by
    have hPos := hYData.1
    rw [hFactor, hZero, Nat.mul_zero] at hPos
    omega)
  let d := u * j
  have hd : 2 ^ 64 ≤ d := huFloor.trans (Nat.le_mul_of_pos_right _ hj)
  have hdY : d * y = Y := by rw [hFactor]; dsimp only [d]; ac_rfl
  have hyLe : y ≤ Y / 2 ^ 64 := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < (2 : ℕ)))).mpr
    rw [Nat.mul_comm y, ← hdY]
    exact Nat.mul_le_mul_right y hd
  have hCap : Y / 2 ^ 64 + 1 ≤ 2 ^ middleElevenSupplierSizeExponent (n.factorization 11) := by
    change ((1 + 11 ^ n.factorization 11) / 122) / 2 ^ 64 + 1 ≤ 2 ^ middleElevenSupplierSizeExponent (n.factorization 11)
    rcases he with he | he <;> rw [he] <;> decide +kernel
  exact ⟨d, hd, hdY, (Nat.succ_le_succ hyLe).trans hCap⟩

/-- A divisor of the eleven supplier has binary successor weight below
the cutoff for its exponent. -/
theorem core45_middle_eleven_successor_weight_lt {n b r : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 1214 ∨ n.factorization 11 = 1294) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    E.card = 1 → ∀ y ∈ E, r ∣ y + 1 → padicValNat 2 (r + 1) < middleElevenDirectWeightCutoff (n.factorization 11) := by
  intro P T G Y E hE y hyE hDiv
  obtain ⟨d, hd, hdY, _⟩ := core45_eleven_cofactor_at_1214_or_1294 h hS hm4 he4 hb hCore he hE y hyE
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hy : 1 ≤ y := (by decide : (1 : ℕ) ≤ 10 ^ 45).trans (Finset.mem_filter.mp hyG).2.le
  change d * y = (1 + 11 ^ n.factorization 11) / 122 at hdY
  by_contra! hLarge
  exact middle_eleven_successor_weight_impossible he hd hy hdY hDiv
    ((pow_dvd_pow 2 hLarge).trans pow_padicValNat_dvd)

#print axioms core45_eleven_cofactor_at_1214_or_1294
#print axioms core45_middle_eleven_successor_weight_lt

end OMA.Erdos1052Z11Core45ElevenSupplierAt1214And1294
