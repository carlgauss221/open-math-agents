import Erdos1052Z11NearSixteenNoFiveBlocks
import Erdos1052Z11NearFourBlocksElevenPrefix
import Erdos1052Z11NearFourSeedRepresentatives
import Erdos1052Z11NearFiveBlocksRelativeBound
import Erdos1052Z11ElevenSquareSeedBlocks
import Erdos1052Z11NearElevenSquareBlocks
import Erdos1052Z11NearElevenSquareFoldedGap
import Erdos1052Z11NearElevenSquareJointBudget
import Erdos1052Z11NearElevenSquareSophieResidues
import Erdos1052Z11SophieJointSuccessorWeight
import Erdos1052Z11ThreeElevenSuccessorWeights
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenNoElevenSquare

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45ElevenExponentCases (core45_thirteen_not_dvd)
open OMA.Erdos1052Z11NearSixteenNoFiveBlocks (core45_near_sixteen_half_index_power_sum_three)
open OMA.Erdos1052Z11NearFourBlocksElevenPrefix (core45_near_four_seed_tail_at_sixteen)
open OMA.Erdos1052Z11NearFourSeedRepresentatives (four_seed_representatives)
open OMA.Erdos1052Z11NearFiveBlocksRelativeBound (core45_near_four_blocks_eleven_supplier)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (normalized_sophie_binary_blocks)
open OMA.Erdos1052Z11NearElevenSquareBlocks (near_eleven_square_blocks)
open OMA.Erdos1052Z11NearElevenSquareFoldedGap (core45_near_square_binary_half_lt_6750)
open OMA.Erdos1052Z11NearElevenSquareJointBudget
  (eleven_prefix_weight_le_327 joint_eleven_successor_lower two_sophie_successor_powers_le)
open OMA.Erdos1052Z11NearElevenSquareSophieResidues (sophie_successors_le_328_at_6750)
open OMA.Erdos1052Z11SophieJointSuccessorWeight (sophie_joint_successor_weight_648)
open OMA.Erdos1052Z11ThreeElevenSuccessorWeights (two_eleven_successor_weights)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 4120

/-- When the eleven half-index is a square, the nonseed successor exceeds
each of its possible eleven-seed suppliers. -/
theorem core45_near_sixteen_no_eleven_square {n b c q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hq : q.Prime) (hSquare : n.factorization 11 / 2 = q ^ 2) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → False := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let w (p : ℕ) := padicValNat 11 (p + 1)
  change T.card ≤ 16 → False
  intro hCount
  have hmLo := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hsLo : 2503 ≤ s := by dsimp only [s, m]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s, m]; omega)
  have hsEq : 2 * s = m := by dsimp only [s, m]; omega
  have heEq : e = 2 * q ^ 2 := by dsimp only [e]; omega
  have hqDiv : q ∣ e / 2 := hSquare.symm ▸ dvd_pow_self q (by decide : 2 ≠ 0)
  have hPerfect : Erdos1052ElevenExponentExclusions.ProductPerfect n := ⟨prod_eq_two_mul h, h.2⟩
  have hqLo := Erdos1052ElevenExponentExclusions.eleven_half_prime_dvd_ge_191
    hPerfect hS he4 hm4 (core45_thirteen_not_dvd h hS hm4 he4 hb hCore) hq hqDiv
  have hqOdd := hq.odd_of_ne_two (by omega)
  have heLo : 72962 ≤ e := by
    rw [heEq]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hqLo 2)
  obtain ⟨a, g, hX, haLo, hgLo, haHi, hgHi, hMinus, hPlus⟩ :=
    normalized_sophie_binary_blocks hsOdd hsLo
  obtain ⟨d, f, hY, hdSize, hfSize, hdRaw, hfRaw, hdHi, hfHi, hfHuge⟩ :=
    near_eleven_square_blocks hqOdd hqLo
  rw [← heEq] at hY hfRaw hfHi
  let A : List ℕ := [a,g]
  let B : List ℕ := [d,f]
  have hAProd : A.prod = (2 ^ m + 1) / 5 := by rw [← hsEq, hX]; simp [A]
  have hBProd : B.prod = (1 + 11 ^ e) / 122 := by rw [hY]; simp [B]
  have hSize : (5 : ℕ) * 10 ^ 751 < 2 ^ (s - 1) :=
    (by decide +kernel : (5 : ℕ) * 10 ^ 751 < 2 ^ 2502).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hALarge (p : ℕ) (hp : p ∈ A) : 10 ^ 751 < p := by
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Nat.lt_of_mul_lt_mul_left (hSize.trans_le haLo)
    · exact Nat.lt_of_mul_lt_mul_left (hSize.trans_le hgLo)
  have hBLarge (p : ℕ) (hp : p ∈ B) : 5 * 10 ^ 395 < p := by
    simp only [B, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hdSize
    · exact hfSize
  obtain ⟨U, r, hTail⟩ := core45_near_four_seed_tail_at_sixteen h hS hm4 he4 hb hCore hc hcD
    (by omega : 382 ≤ e) hAProd hBProd
    (fun p hp => (by decide +kernel : (5 : ℕ) * 10 ^ 395 ≤ 10 ^ 751).trans_lt (hALarge p hp))
    hBLarge (by rfl : A.length + B.length = 4) hCount
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hSeeds : (A ++ B).prod ∣ ∏ p ∈ T, p := by
    rw [List.prod_append, hAProd, hBProd]
    exact (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  obtain ⟨R⟩ := four_seed_representatives hTail hPrime hSeeds
  have hUPos (p : ℕ) (hp : p ∈ U) : 0 < p := (hPrime p (hTail.prefix_subset hp)).pos
  have hUProdPos : 0 < ∏ p ∈ U, p := Finset.prod_pos hUPos
  have hCofactor (d : ℕ) (hd : d ∈ [R.du,R.dv,R.dx,R.dy]) : d ≤ 10 ^ 337 :=
    (Nat.le_of_dvd hUProdPos (R.cofactor_dvd d hd)).trans hTail.prefix_prod
  have hJoint : R.dx * R.dy ≤ 10 ^ 337 :=
    (Nat.le_of_dvd hUProdPos R.eleven_cofactor_prod_dvd).trans hTail.prefix_prod
  have hResidue {v : ℕ} (hv : 382 ≤ v) : Nat.ModEq (11 ^ 382) (1 + 11 ^ v) 1 := by
    have hdvd : (11 : ℕ) ^ 382 ∣ 11 ^ v := Nat.pow_dvd_pow 11 hv
    simpa only [Nat.add_zero] using hdvd.modEq_zero_nat.add_left 1
  have hdMod : Nat.ModEq (11 ^ 382) (122 * (R.x * R.dx)) 1 := by
    have hEq : 1 + 11 ^ (2 * q) = 122 * (R.x * R.dx) :=
      hdRaw.trans (congrArg (122 * ·) R.x_eq)
    rw [← hEq]
    exact hResidue (by omega)
  have hfMod : Nat.ModEq (11 ^ 382) (R.y * R.dy) 1 := by
    have hEqMod : Nat.ModEq (11 ^ 382) ((1 + 11 ^ (2 * q)) * f) 1 := by
      rw [← hfRaw]
      exact hResidue (by omega)
    have hMod : Nat.ModEq (11 ^ 382) ((1 + 11 ^ (2 * q)) * f) f := by
      simpa only [Nat.one_mul] using (hResidue (by omega : 382 ≤ 2 * q)).mul (Nat.ModEq.refl f)
    simpa only [R.y_eq] using hMod.symm.trans hEqMod
  have hEleven := two_eleven_successor_weights
    (R.cofactor_pos R.dx (by simp)) (R.cofactor_pos R.dy (by simp)) hJoint
    ⟨122,1,by decide,by decide,by decide,by decide,hdMod⟩
    ⟨1,1,by decide,by decide,by decide,by decide,by simpa only [Nat.one_mul] using hfMod⟩
  change w R.x + w R.y ≤ 328 at hEleven
  obtain ⟨i, hi, _, hiEq⟩ := hMinus
  obtain ⟨j, hj, _, hjEq⟩ := hPlus
  have hD : i * R.du ≤ 5 * 10 ^ 337 := Nat.mul_le_mul hi (hCofactor _ (by simp))
  have hE : j * R.dv ≤ 5 * 10 ^ 337 := Nat.mul_le_mul hj (hCofactor _ (by simp))
  have hURaw : (2 : ℕ) ^ s + 1 - 2 ^ ((s + 1) / 2) = R.u * (i * R.du) := calc
    _ = i * a := hiEq
    _ = i * (R.u * R.du) := congrArg (i * ·) R.u_eq
    _ = _ := by ac_rfl
  have hVRaw : (2 : ℕ) ^ s + 1 + 2 ^ ((s + 1) / 2) = R.v * (j * R.dv) := calc
    _ = j * g := hjEq
    _ = j * (R.v * R.dv) := congrArg (j * ·) R.v_eq
    _ = _ := by ac_rfl
  have huHi : R.u ≤ 2 ^ (s + 1) :=
    (Nat.le_of_dvd (hALarge a (by simp [A])).pos ⟨R.du, R.u_eq⟩).trans haHi
  have hvHi : R.v ≤ 2 ^ (s + 1) :=
    (Nat.le_of_dvd (hALarge g (by simp [A])).pos ⟨R.dv, R.v_eq⟩).trans hgHi
  have hPrefix := eleven_prefix_weight_le_327 hTail.prefix_card hUPos hTail.prefix_prod
  change (∑ p ∈ U, w p) ≤ 327 at hPrefix
  have hCoreWeight := core45_eleven_successor_weight_le hb
  change (∑ p ∈ C, w p) ≤ 80 at hCoreWeight
  have hEWeight := core45_eleven_weight_eq hP hBalance hm4 he4
  change e = ∑ p ∈ P, w p at hEWeight
  rw [← Finset.sum_sdiff hCP] at hEWeight
  change e = (∑ p ∈ T, w p) + ∑ p ∈ C, w p at hEWeight
  rw [← Finset.sum_sdiff hTail.prefix_subset, R.tail_sum w] at hEWeight
  let k := (∑ p ∈ U, w p) + (∑ p ∈ C, w p) + (w R.x + w R.y)
  have hK : k ≤ 735 := by dsimp only [k]; omega
  have hVal : e = w r + ((w R.u + w R.v) + k) := by dsimp only [k]; omega
  have hrTwo : (2 : ℕ) ^ (2 * s - 1466) ∣ r + 1 := by
    rw [hsEq]
    exact two_pow_dvd_of_binary_weight hTail.nonseed_weight
  obtain ⟨z, hz, hzDvd, _, hrLe⟩ :=
    core45_near_four_blocks_eleven_supplier h hS hm4 he4 hb hCore hAProd hALarge
      (by simp [A] : 2 ≤ A.length) hTail
  have hzT : z ∈ T := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz).1
  obtain ⟨j, hj, hjDvd⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp (hPrime z hzT))).mp hzDvd
  have hdBound : d ≤ (11 : ℕ) ^ (e - 2 * q) := by
    have hqMul : q * 2 ≤ q * q := Nat.mul_le_mul_left q (by omega)
    rw [pow_two] at heEq
    exact hdHi.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hrHi : r + 1 ≤ (11 : ℕ) ^ (e - 2 * q) := by
    apply hrLe.trans ((Nat.le_of_dvd (hBLarge j hj).pos hjDvd).trans ?_)
    simp only [B, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact hdBound
    · exact hfHi
  have hqHi : q < 550 := by
    by_contra! hqBig
    have hSmall := sophie_joint_successor_weight_648 hsOdd hsLo hD hE hURaw hVRaw
    have hAPower := two_sophie_successor_powers_le huHi hvHi hSmall
    have hOther : (11 : ℕ) ^ ((w R.u + w R.v) + k) ≤ 11 ^ (299 + 1084) * 2 ^ (s + 2) := calc
      _ ≤ (11 ^ 648 * 2 ^ (s + 2)) * 11 ^ 735 := by
        rw [pow_add]
        exact Nat.mul_le_mul hAPower (Nat.pow_le_pow_right (by decide) hK)
      _ = _ := by rw [show 299 + 1084 = 648 + 735 by decide, pow_add]; ac_rfl
    have hScale : (11 : ℕ) ^ 299 * 2 ^ (s + 2) ≤ 2 ^ (2 * s - 1466) := calc
      _ ≤ (2 : ℕ) ^ (s - 1468) * 2 ^ (s + 2) := Nat.mul_le_mul_right _
        ((by decide +kernel : (11 : ℕ) ^ 299 ≤ 2 ^ 1035).trans
          (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
      _ = _ := by rw [← pow_add]; congr 1; omega
    have hLarge := joint_eleven_successor_lower (by omega : 1084 ≤ e) hVal hOther hScale hrTwo
    have hStrict : (11 : ℕ) ^ (e - 2 * q) < 11 ^ (e - 1084) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    exact hStrict.not_ge (hLarge.trans hrHi)
  have hxHi : R.x ≤ 10 ^ 1146 := calc
    _ ≤ d := Nat.le_of_dvd hdSize.pos ⟨R.dx, R.x_eq⟩
    _ ≤ (11 : ℕ) ^ 1100 := hdHi.trans (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := by decide +kernel
  have hsHi := core45_near_square_binary_half_lt_6750 h hS hm4 he4 hb hCore
    heLo hsEq hTail R haLo hgLo hfHuge hxHi
  obtain ⟨hu328, hv328⟩ := sophie_successors_le_328_at_6750 hsLo hsHi hsOdd hD hE hURaw hVRaw
  change w R.u ≤ 328 at hu328
  change w R.v ≤ 328 at hv328
  have hOther : (11 : ℕ) ^ ((w R.u + w R.v) + k) ≤ 11 ^ (1023 + 368) * 2 ^ 0 := by
    rw [pow_zero, Nat.mul_one]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hScale : (11 : ℕ) ^ 1023 * 2 ^ 0 ≤ 2 ^ (2 * s - 1466) := by
    rw [pow_zero, Nat.mul_one]
    exact (by decide +kernel : (11 : ℕ) ^ 1023 ≤ 2 ^ 3540).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hrLower := joint_eleven_successor_lower (by omega : 368 ≤ e) hVal hOther hScale hrTwo
  exact (Nat.pow_lt_pow_right (by decide : 1 < (11 : ℕ))
    (by omega : e - 2 * q < e - 368)).not_ge (hrLower.trans hrHi)

/-- The eleven half-index is prime in the close profiles under this cap. -/
theorem core45_near_sixteen_eleven_half_prime {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → (n.factorization 11 / 2).Prime := by
  dsimp only
  intro hCount
  obtain ⟨_, q, a, d, _, hq, ha, hd, hSum, _, ht⟩ :=
    core45_near_sixteen_half_index_power_sum_three h hS hm4 he4 hb hCore hc hcD hCount
  have hCases : d = 1 ∨ d = 2 := by omega
  rcases hCases with rfl | rfl
  · simpa only [ht, pow_one] using hq
  · exact (core45_near_sixteen_no_eleven_square h hS hm4 he4 hb hCore hc hcD hq ht hCount).elim

#print axioms core45_near_sixteen_no_eleven_square
#print axioms core45_near_sixteen_eleven_half_prime

end OMA.Erdos1052Z11NearSixteenNoElevenSquare
