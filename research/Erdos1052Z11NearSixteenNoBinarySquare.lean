import Erdos1052Z11NearSixteenNoElevenSquare
import Erdos1052Z11NearBinarySquareBlock
import Erdos1052Z11NearBinarySquareRepresentatives
import Erdos1052Z11NearBinarySquareQuotientResidues
import Erdos1052Z11NearFourHugeBlockGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenNoBinarySquare

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_half_prime_ge_2503)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11NearSixteenNoFiveBlocks (core45_near_sixteen_half_index_power_sum_three)
open OMA.Erdos1052Z11NearSixteenNoElevenSquare (core45_near_sixteen_eleven_half_prime)
open OMA.Erdos1052Z11NearFourBlocksElevenPrefix (core45_near_four_seed_tail_at_sixteen)
open OMA.Erdos1052Z11NearBinarySquareRepresentatives (binary_square_representatives)
open OMA.Erdos1052Z11NearFiveBlocksRelativeBound (core45_near_four_blocks_eleven_supplier)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (normalized_sophie_binary_blocks)
open OMA.Erdos1052Z11NearBinarySquareBlock (near_binary_square_third_block)
open OMA.Erdos1052Z11NearBinarySquareQuotientResidues (binary_square_quotient_successor_le_328)
open OMA.Erdos1052Z11NearFourHugeBlockGap (core45_near_no_four_huge_blocks)
open OMA.Erdos1052Z11NearElevenSquareJointBudget (eleven_prefix_weight_le_327 joint_eleven_successor_lower)
open OMA.Erdos1052Z11NearElevenSquareSophieResidues (sophie_successors_le_328_at_6750)
open OMA.Erdos1052Z11ThreeElevenSuccessorWeights (two_eleven_successor_weights)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 19000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 6200

/-- A binary square would force a nonseed larger than the only available
eleven-seed supplier. -/
theorem core45_near_sixteen_no_binary_square {n b c p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hp : p.Prime) (hSquare : padicValNat 2 n / 2 = p ^ 2) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → False := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let Y := (1 + 11 ^ e) / 122
  let w (q : ℕ) := padicValNat 11 (q + 1)
  change T.card ≤ 16 → False
  intro hCount
  have hmEq : m = 2 * p ^ 2 := by dsimp only [m]; omega
  have hpDiv : p ∣ m / 2 := hSquare.symm ▸ dvd_pow_self p (by decide : 2 ≠ 0)
  have hpLo := core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hp hpDiv
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hpOdd' := Nat.odd_iff.mp hpOdd
  have hmLo : 12530018 ≤ m := by
    rw [hmEq]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hpLo 2)
  have heCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
  have he382 : 382 ≤ e := by rcases heCases with hx | hx | hx <;> omega
  obtain ⟨a, g, hAB, haLo, hgLo, _, _, hMinus, hPlus⟩ :=
    normalized_sophie_binary_blocks hpOdd hpLo
  obtain ⟨d, hThird, hdLarge⟩ := near_binary_square_third_block hpOdd hpLo
  let A : List ℕ := [a,g,d]
  let B : List ℕ := [Y]
  have hFive : 5 ∣ (2 : ℕ) ^ (2 * p) + 1 :=
    five_dvd_binary_seed (by omega : (2 * p) % 4 = 2)
  have hRawAB : (2 : ℕ) ^ (2 * p) + 1 = 5 * (a * g) := by
    rw [← hAB]
    exact (Nat.mul_div_cancel' hFive).symm
  have hAProd : A.prod = (2 ^ m + 1) / 5 := by
    rw [hmEq, hThird, hRawAB, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < (5 : ℕ))]
    simp [A, mul_assoc]
  have hBProd : B.prod = Y := by simp [B]
  have hABig (L : ℕ) (hL : 5 * L < (2 : ℕ) ^ (p - 1)) (hD : L ≤ 10 ^ 900)
      (q : ℕ) (hq : q ∈ A) : L < q := by
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Nat.lt_of_mul_lt_mul_left (hL.trans_le haLo)
    · exact Nat.lt_of_mul_lt_mul_left (hL.trans_le hgLo)
    · exact hD.trans_lt hdLarge
  have hALarge (q : ℕ) (hq : q ∈ A) : 10 ^ 751 < q := hABig _
    ((by decide +kernel : (5 : ℕ) * 10 ^ 751 < 2 ^ 2502).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))) (by decide +kernel) q hq
  have hYSize : 5 * 10 ^ 395 < Y :=
    (by decide +kernel : (5 : ℕ) * 10 ^ 395 < (1 + 11 ^ 382) / 122).trans_le
      (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he382) 1))
  obtain ⟨U, r, hTail⟩ := core45_near_four_seed_tail_at_sixteen h hS hm4 he4 hb hCore hc hcD
    he382 hAProd hBProd
    (fun q hq => (by decide +kernel : (5 : ℕ) * 10 ^ 395 ≤ 10 ^ 751).trans_lt (hALarge q hq))
    (fun q hq => by simpa only [B, List.mem_singleton.mp hq] using hYSize)
    (by rfl : A.length + B.length = 4) hCount
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (q : ℕ) (hq : q ∈ T) : q.Prime := (hP q (Finset.mem_sdiff.mp hq).1).1
  obtain ⟨x, _, hxDiv, _, hxLo⟩ := core45_near_four_blocks_eleven_supplier
    h hS hm4 he4 hb hCore hAProd hALarge (by simp [A] : 2 ≤ A.length) hTail
  have hrY : r + 1 ≤ Y := hxLo.trans (Nat.le_of_dvd hYSize.pos (hBProd ▸ hxDiv))
  have hrTwo : (2 : ℕ) ^ (m - 1466) ∣ r + 1 := two_pow_dvd_of_binary_weight hTail.nonseed_weight
  have hrPow := Nat.le_of_dvd (Nat.succ_pos r) hrTwo
  have he1000 : 1000 ≤ e := by
    by_contra! heShort
    have hUpper : Y ≤ (1 : ℕ) + 11 ^ 1000 := (Nat.div_le_self _ _).trans
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) heShort.le) 1)
    have hrFloor : (2 : ℕ) ^ 4000 ≤ r + 1 :=
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 4000 ≤ m - 1466)).trans hrPow
    exact (by decide +kernel : (1 : ℕ) + 11 ^ 1000 < 2 ^ 4000).not_ge
      (hrFloor.trans (hrY.trans hUpper))
  have hpHi : p < 2910 := by
    by_contra! hpLarge
    have hASize := hABig (10 ^ 872)
      ((by decide +kernel : (5 : ℕ) * 10 ^ 872 < 2 ^ 2909).trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))) (by decide +kernel)
    have hYBig : (10 : ℕ) ^ 872 < Y :=
      (by decide +kernel : (10 : ℕ) ^ 872 < (1 + 11 ^ 1000) / 122).trans_le
        (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he1000) 1))
    exact core45_near_no_four_huge_blocks h hS hm4 he4 hb hCore he1000 hTail hASize
      (fun q hq => by simpa only [B, List.mem_singleton.mp hq] using hYBig)
  have hSeeds : (A ++ B).prod ∣ ∏ q ∈ T, q := by
    rw [List.prod_append, hAProd, hBProd]
    exact (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  obtain ⟨R⟩ := binary_square_representatives hTail hPrime hSeeds
  have hUPos (q : ℕ) (hq : q ∈ U) : 0 < q := (hPrime q (hTail.prefix_subset hq)).pos
  have hUProdPos : 0 < ∏ q ∈ U, q := Finset.prod_pos hUPos
  have hCofactor (d : ℕ) (hd : d ∈ [R.du,R.dv,R.dz,R.dx]) : d ≤ 10 ^ 337 :=
    (Nat.le_of_dvd hUProdPos (R.cofactor_dvd d hd)).trans hTail.prefix_prod
  obtain ⟨i, hi, _, hiEq⟩ := hMinus
  obtain ⟨j, hj, _, hjEq⟩ := hPlus
  have hD : i * R.du ≤ 5 * 10 ^ 337 := Nat.mul_le_mul hi (hCofactor _ (by simp))
  have hE : j * R.dv ≤ 5 * 10 ^ 337 := Nat.mul_le_mul hj (hCofactor _ (by simp))
  have huRaw : (2 : ℕ) ^ p + 1 - 2 ^ ((p + 1) / 2) = R.u * (i * R.du) := calc
    _ = i * a := hiEq
    _ = i * (R.u * R.du) := congrArg (i * ·) R.u_eq
    _ = _ := by ac_rfl
  have hvRaw : (2 : ℕ) ^ p + 1 + 2 ^ ((p + 1) / 2) = R.v * (j * R.dv) := calc
    _ = j * g := hjEq
    _ = j * (R.v * R.dv) := congrArg (j * ·) R.v_eq
    _ = _ := by ac_rfl
  obtain ⟨hu328, hv328⟩ := sophie_successors_le_328_at_6750 hpLo (by omega) hpOdd hD hE huRaw hvRaw
  have hz328 := binary_square_quotient_successor_le_328 hpLo hpHi hpOdd (hCofactor R.dz (by simp))
    (hThird.trans (congrArg (((2 : ℕ) ^ (2 * p) + 1) * ·) R.z_eq))
  have h122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hYRaw : 1 + 11 ^ e = 122 * Y := (Nat.mul_div_cancel' h122).symm
  have hYMod : Nat.ModEq (11 ^ 382) (122 * (R.x * R.dx)) 1 := by
    have hEq : 1 + 11 ^ e = 122 * (R.x * R.dx) := hYRaw.trans (congrArg (122 * ·) R.x_eq)
    rw [← hEq]
    have hdvd : (11 : ℕ) ^ 382 ∣ 11 ^ e := Nat.pow_dvd_pow 11 he382
    simpa only [Nat.add_zero] using hdvd.modEq_zero_nat.add_left 1
  have hEleven := two_eleven_successor_weights (u := R.x) (v := 1) (du := R.dx) (dv := 1)
    (R.cofactor_pos _ (by simp)) (by decide) (by simpa only [Nat.mul_one] using hCofactor R.dx (by simp))
    ⟨122,1,by decide,by decide,by decide,by decide,hYMod⟩
    ⟨1,1,by decide,by decide,by decide,by decide,by decide⟩
  have hx328 : w R.x ≤ 328 := (Nat.le_add_right (w R.x) _).trans hEleven
  have hPrefix := eleven_prefix_weight_le_327 hTail.prefix_card hUPos hTail.prefix_prod
  change (∑ q ∈ U, w q) ≤ 327 at hPrefix
  have hCoreWeight := core45_eleven_successor_weight_le hb
  change (∑ q ∈ C, w q) ≤ 80 at hCoreWeight
  have hEWeight := core45_eleven_weight_eq hP hBalance hm4 he4
  change e = ∑ q ∈ P, w q at hEWeight
  rw [← Finset.sum_sdiff hCP] at hEWeight
  change e = (∑ q ∈ T, w q) + ∑ q ∈ C, w q at hEWeight
  rw [← Finset.sum_sdiff hTail.prefix_subset, R.tail_sum w] at hEWeight
  let k := (∑ q ∈ U, w q) + (∑ q ∈ C, w q) + (w R.u + w R.v + w R.z + w R.x)
  have hVal : e = w r + k := by dsimp only [k]; omega
  have hK : k ≤ 1719 := by
    change w R.u ≤ 328 at hu328
    change w R.v ≤ 328 at hv328
    change w R.z ≤ 328 at hz328
    dsimp only [k]
    omega
  have hOther : (11 : ℕ) ^ k ≤ 11 ^ (1719 + 0) * 2 ^ 0 := by
    rw [pow_zero, Nat.mul_one, Nat.add_zero]
    exact Nat.pow_le_pow_right (by decide) hK
  have hScale : (11 : ℕ) ^ 1719 * 2 ^ 0 ≤ 2 ^ (m - 1466) := by
    rw [pow_zero, Nat.mul_one]
    exact (by decide +kernel : (11 : ℕ) ^ 1719 ≤ 2 ^ 6000).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hLower : (11 : ℕ) ^ e ≤ r + 1 := by
    simpa only [Nat.sub_zero] using joint_eleven_successor_lower (Nat.zero_le e) hVal hOther hScale hrTwo
  have hYSmall : Y < (11 : ℕ) ^ e := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 122)).mpr
    have hPos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
    omega
  exact hYSmall.not_ge (hLower.trans hrY)

/-- At the sixteen-exterior cap, both seed half-indices must be prime
in the close-prime profiles. -/
theorem core45_near_sixteen_prime_half_indices {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      (padicValNat 2 n / 2).Prime ∧ (n.factorization 11 / 2).Prime := by
  dsimp only
  intro hCount
  refine ⟨?_, core45_near_sixteen_eleven_half_prime h hS hm4 he4 hb hCore hc hcD hCount⟩
  obtain ⟨p, _, a, d, hp, _, ha, hd, hSum, hm, _⟩ :=
    core45_near_sixteen_half_index_power_sum_three h hS hm4 he4 hb hCore hc hcD hCount
  have hCases : a = 1 ∨ a = 2 := by omega
  rcases hCases with rfl | rfl
  · simpa only [hm, pow_one] using hp
  · exact (core45_near_sixteen_no_binary_square h hS hm4 he4 hb hCore hc hcD hp hm hCount).elim

#print axioms core45_near_sixteen_no_binary_square
#print axioms core45_near_sixteen_prime_half_indices

end OMA.Erdos1052Z11NearSixteenNoBinarySquare
