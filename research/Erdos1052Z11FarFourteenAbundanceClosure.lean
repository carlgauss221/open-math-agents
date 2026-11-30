import Erdos1052Z11LargeTailAbundanceGap
import Erdos1052Z11LargeNonseedAtFourteen
import Erdos1052Z11ThreeExteriorSeedPartition
import Erdos1052Z11SoleBinarySourceObstruction
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarFourteenAbundanceClosure

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11LargeNonseedAtFourteen (core45_large_nonseed_at_fourteen)
open OMA.Erdos1052Z11ThreeExteriorSeedPartition (partition_three_exterior_seed_primes)
open OMA.Erdos1052Z11SoleBinarySourceObstruction (binary_seed_quotient_cannot_supply_large_successor_of_budget)
open OMA.Erdos1052Z11LargeTailAbundanceGap (no_abundance_balance_of_large_tail)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 13000
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 5100

/-- The actual product of either 45-prime core has at most 353 digits. -/
private theorem core_product_bound {b : ℕ} (hb : b ∈ partners) :
    (∏ p ∈ coreWith2179742219647188991 b, p) ≤ (10 : ℕ) ^ 353 :=
  (by decide +kernel : ∀ a ∈ partners,
    (∏ p ∈ coreWith2179742219647188991 a, p) ≤ (10 : ℕ) ^ 353) b hb

/-- With eleven small exteriors, the three remaining places for a binary
seed divisor, an eleven seed divisor and a nonseed prime contradict abundance. -/
theorem core45_tail_impossible_of_eleven_small_exteriors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 →
    (∃ U ⊆ T, U.card = 11 ∧ (∀ p ∈ U, p < 10 ^ 72) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1083 ∧ (∏ p ∈ U, p) ≤ 10 ^ 337) → False := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change T.card ≤ 14 → _
  rintro hCount ⟨U, hU, hUCard, hUSmall, hUVal, hUProd⟩
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hTPrime (a : ℕ) (ha : a ∈ T) : a.Prime := (hP a (Finset.mem_sdiff.mp ha).1).1
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hmEven : m % 2 = 0 := by omega
  have heEven : e % 2 = 0 := by omega
  have hSmallX : (∏ a ∈ U, a) < X := hUProd.trans_lt
    ((by decide +kernel : (10 : ℕ) ^ 337 < (2 ^ 5006 + 1) / 5).trans_le
      (Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hmLo) 1)))
  have hSmallY : (∏ a ∈ U, a) < Y := hUProd.trans_lt
    ((by decide +kernel : (10 : ℕ) ^ 337 < (1 + 11 ^ 382) / 122).trans_le
      (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he382) 1)))
  obtain ⟨_, _, _, _, r, hr, _, _, _, _, _, _, _, hrNoB, hrNoF, _, hrHuge, _, _⟩ :=
    core45_large_nonseed_at_fourteen h hS hm4 he4 hb hCore he382 hCount
  have hrNotU : r ∉ U := fun hrU => (hUSmall r hrU).not_ge
    ((by decide : (10 : ℕ) ^ 72 ≤ 10 ^ 208).trans hrHuge.le)
  have hrRest : r ∈ T \ U := Finset.mem_sdiff.mpr ⟨hr, hrNotU⟩
  have hFive : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have hXDiv : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd hFive
  have hYDiv : Y ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec heEven).1
  obtain ⟨hSeed, hCome⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  obtain ⟨p, hp, q, hq, hpX, hqY, hpq, hpr, hqr, hRest, hXSupport, _⟩ :=
    partition_three_exterior_seed_primes hTPrime hU hUCard hCount hSmallX hSmallY
      hSeed hCome hrRest (fun h => hrNoB (h.trans hXDiv)) (fun h => hrNoF (h.trans hYDiv))
  have hpInfo := hP p (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have hqInfo := hP q (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).1
  have hrInfo := hP r (Finset.mem_sdiff.mp hr).1
  let dX := X / p
  let d := 5 * dX
  have hFactor : p * dX = X := Nat.mul_div_cancel' hpX
  have hPart : dX ∣ ∏ a ∈ U, a := by
    apply Nat.dvd_of_mul_dvd_mul_left hpInfo.1.pos
    exact hFactor.symm ▸ hXSupport
  have hUPos : 0 < ∏ a ∈ U, a := Finset.prod_pos fun a ha => (hTPrime a (hU ha)).pos
  have hdPos : 0 < d := Nat.mul_pos (by decide) (Nat.pos_of_dvd_of_pos hPart hUPos)
  have hdCap : d ≤ 5 * 10 ^ 337 := Nat.mul_le_mul_left 5 ((Nat.le_of_dvd hUPos hPart).trans hUProd)
  have hBinary : d * p = 2 ^ m + 1 := calc
    _ = 5 * (p * dX) := by dsimp only [d]; ac_rfl
    _ = _ := by rw [hFactor, show 5 * X = 2 ^ m + 1 from Nat.mul_div_cancel' hFive]
  have hpWeight : w p = 1 :=
    binary_weight_of_even_seed hpInfo.1 hpInfo.2 hmEven (hpX.trans hXDiv)
  have hqWeight : w q = 1 :=
    binary_weight_of_even_seed hqInfo.1 hqInfo.2 heEven (by simpa only [Nat.add_comm] using hqY.trans hYDiv)
  have hVal : m = (∑ a ∈ T \ U, w a) + (∑ a ∈ U, w a) + 379 := by
    rw [Finset.sum_sdiff hU]
    exact exterior_binary_weight hP E hm4 he4 hb hCP
  rw [hRest, Finset.sum_insert (show p ∉ ({q, r} : Finset ℕ) by simp [hpq, hpr]),
    Finset.sum_insert (show q ∉ ({r} : Finset ℕ) by simpa), Finset.sum_singleton,
    hpWeight, hqWeight] at hVal
  change (∑ a ∈ U, w a) ≤ 1083 at hUVal
  have hrPow : 2 ^ (m - 1465) ∣ r + 1 := two_pow_dvd_of_binary_weight (by omega : m - 1465 ≤ w r)
  have hrDvd : r ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ a ∈ P, (a + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun a => a) (Finset.mem_sdiff.mp hr).1).mul_left _
  have hrSimple := (hrInfo.1.dvd_mul.mp hrDvd).resolve_left
    fun hBoth => (hrInfo.1.dvd_mul.mp hBoth).elim hrNoB hrNoF
  obtain ⟨s, hsP, hSupply⟩ := (hrInfo.1.prime.dvd_finsetProd_iff (fun a => a + 1)).mp hrSimple
  have hsFloor : r + 1 ≤ s := by
    have hSize := two_mul_le hrInfo.1 hrInfo.2 (hP s hsP).1 (hP s hsP).2 hSupply
    have hTwo := hrInfo.1.two_le
    omega
  have hsU : s ∉ U := fun hsU => (hUSmall s hsU).not_ge
    ((by decide : (10 : ℕ) ^ 72 ≤ 10 ^ 208).trans
      (hrHuge.le.trans (Nat.le_of_succ_le hsFloor)))
  have hsC : s ∉ C := by
    have hSmall : ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, p < 10 ^ 39 := by
      decide +kernel
    exact fun hsC => (hSmall b hb s hsC).not_ge
      ((by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 208).trans (hrHuge.le.trans (Nat.le_of_succ_le hsFloor)))
  have hsRest : s ∈ T \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hsP, hsC⟩, hsU⟩
  rw [hRest] at hsRest
  simp only [Finset.mem_insert, Finset.mem_singleton] at hsRest
  have hsEq : s = q := by
    rcases hsRest with rfl | hEq | rfl
    · exact (binary_seed_quotient_cannot_supply_large_successor_of_budget (g := 1465)
        (by omega) hdPos ((Nat.add_le_add_left hdCap 1).trans_lt (by decide +kernel)) hBinary
        hrInfo.1.pos hrPow hSupply).elim
    · exact hEq
    · omega
  have hScaleR : (10 : ℕ) ^ 700 + 1 < (2 : ℕ) ^ 3000 := by decide +kernel
  have hrBig : (10 : ℕ) ^ 700 < r := Nat.lt_of_succ_lt_succ
    ((hScaleR.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 3000 ≤ m - 1465))).trans_le
      (Nat.le_of_dvd (Nat.succ_pos r) hrPow))
  have hqBig : (10 : ℕ) ^ 700 < q := hrBig.trans_le (Nat.le_of_succ_le (hsEq ▸ hsFloor))
  have hpBig : (10 : ℕ) ^ 700 < p := by
    by_contra! hpLe
    have hTooSmall := (Nat.mul_le_mul hdCap hpLe).trans_lt
      (by decide +kernel : (5 : ℕ) * 10 ^ 337 * 10 ^ 700 < 2 ^ 5006)
    rw [hBinary] at hTooSmall
    exact (Nat.not_le_of_lt hTooSmall)
      ((Nat.pow_le_pow_right Nat.zero_lt_two hmLo).trans (Nat.le_succ _))
  have hMPow : (10 : ℕ) ^ 700 ≤ 2 ^ m :=
    ((Nat.le_succ _).trans hScaleR.le).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 3000 ≤ m))
  have hEPow : (10 : ℕ) ^ 700 ≤ 11 ^ e := by
    have hqLe := Nat.le_of_dvd (Nat.add_pos_left (by decide : 0 < (1 : ℕ)) _) (hqY.trans hYDiv)
    omega
  let D := C ∪ U
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hDisj : Disjoint C U := Finset.disjoint_left.mpr fun a ha hAu => (Finset.mem_sdiff.mp (hU hAu)).2 ha
  have hDen : (∏ a ∈ D, a) ≤ 10 ^ 690 := by
    change (∏ a ∈ C ∪ U, a) ≤ 10 ^ 690
    rw [Finset.prod_union hDisj, show (10 : ℕ) ^ 690 = 10 ^ 353 * 10 ^ 337 from pow_add (10 : ℕ) 353 337]
    exact Nat.mul_le_mul (core_product_bound hb) hUProd
  have hRestP : P \ D = ({p, q, r} : Finset ℕ) := by
    change P \ (C ∪ U) = _
    rw [show P \ (C ∪ U) = T \ U by
      ext a
      simp only [T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc], hRest]
  have hTailCard : (P \ D).card ≤ 4 := by
    rw [hRestP, Finset.card_insert_of_notMem (show p ∉ ({q, r} : Finset ℕ) by simp [hpq, hpr]),
      Finset.card_pair hqr]
    decide
  have hTail (a : ℕ) (ha : a ∈ P \ D) : 10 ^ 700 ≤ a := by
    rw [hRestP] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hpBig.le
    · exact hqBig.le
    · exact hrBig.le
  exact no_abundance_balance_of_large_tail (fun a ha => (hP a ha).1.pos) hDP hDen hTailCard hTail
    hMPow hEPow (by decide +kernel) (abundance_eq_of_balance hP E)


set_option linter.unusedVariables false in
/-- The earlier, smaller far prefix satisfies the same closing argument. -/
theorem far_tail_with_eleven_impossible {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 →
    (∃ U ⊆ T, U.card = 11 ∧ (∀ p ∈ U, p < 5 * 10 ^ 59) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1004 ∧ (∏ p ∈ U, p) ≤ 10 ^ 304) → False := by
  dsimp only
  rintro hCount ⟨U,hU,hSize,hSmall,hVal,hProd⟩
  exact core45_tail_impossible_of_eleven_small_exteriors h hS hm4 he4 hb hCore he382 hCount
    ⟨U,hU,hSize,fun p hp => (hSmall p hp).trans_le (by decide +kernel),
      hVal.trans (by decide),hProd.trans (by decide +kernel)⟩

end OMA.Erdos1052Z11FarFourteenAbundanceClosure
