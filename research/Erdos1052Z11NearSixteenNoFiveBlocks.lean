import Erdos1052Z11NearSixteenFiveBlockCases
import Erdos1052Z11NearFiveSeedRepresentatives
import Erdos1052Z11NearJointNonseedBound
import Erdos1052Z11NearElevenBlocks
import Erdos1052Z11ElevenCubeBlockData
import Erdos1052Z11CoprimeElevenBlockData
import Erdos1052Z11ElevenSquareSeedBlocks
import Erdos1052Z11SophieJointSuccessorWeight
import Erdos1052Z11ThreeElevenSuccessorWeights
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenNoFiveBlocks

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (core45_thirteen_not_dvd)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11NearSixteenFiveBlockCases (core45_near_sixteen_refined_half_index_cases)
open OMA.Erdos1052Z11NearFiveSeedTail (core45_near_five_seed_tail)
open OMA.Erdos1052Z11NearFiveSeedRepresentatives (five_seed_representatives)
open OMA.Erdos1052Z11NearFiveBlocksRelativeBound (core45_near_five_blocks_eleven_supplier)
open OMA.Erdos1052Z11NearJointNonseedBound (near_five_joint_nonseed_bound eleven_ten_prefix_weight_le_259)
open OMA.Erdos1052Z11NearElevenBlocks (NearElevenBlocks)
open OMA.Erdos1052Z11ElevenCubeBlockData (eleven_cube_block_data)
open OMA.Erdos1052Z11CoprimeElevenBlockData (coprime_eleven_block_data)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (normalized_sophie_binary_blocks)
open OMA.Erdos1052Z11SophieJointSuccessorWeight (sophie_joint_successor_weight)
open OMA.Erdos1052Z11ThreeElevenSuccessorWeights (three_eleven_successor_weights)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq core45_eleven_successor_weight_le)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen
open private mem_of_prime_dvd_prime_product from Erdos1052Z11ExteriorSeedQuotients

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000
set_option exponentiation.threshold 3000

/-- The combined successor valuations make the nonseed too large to have a
supplier when the eleven seed splits into the given three blocks. -/
theorem core45_near_sixteen_impossible_of_three_eleven_blocks {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (he751 : 751 ≤ n.factorization 11) (D : NearElevenBlocks (n.factorization 11)) :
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
  have hmEq : 2 * s = m := by dsimp only [s, m]; omega
  obtain ⟨a, f, hX, haLo, hfLo, haHi, hfHi, hMinus, hPlus⟩ :=
    normalized_sophie_binary_blocks hsOdd hsLo
  let A : List ℕ := [a,f]
  let B : List ℕ := [D.a,D.b,D.c]
  have hAProd : A.prod = (2 ^ m + 1) / 5 := by rw [← hmEq, hX]; simp [A]
  have hBProd : B.prod = (1 + 11 ^ e) / 122 := D.prod_eq
  have hSize : (5 : ℕ) * 10 ^ 751 < 2 ^ (s - 1) :=
    (by decide +kernel : (5 : ℕ) * 10 ^ 751 < 2 ^ 2502).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hALarge (d : ℕ) (hd : d ∈ A) : 10 ^ 751 < d := by
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact Nat.lt_of_mul_lt_mul_left (hSize.trans_le haLo)
    · exact Nat.lt_of_mul_lt_mul_left (hSize.trans_le hfLo)
  have hAUse (d : ℕ) (hd : d ∈ A) : 10 ^ 266 < d :=
    (by decide +kernel : (10 : ℕ) ^ 266 ≤ 10 ^ 751).trans_lt (hALarge d hd)
  obtain ⟨U, r, hTail⟩ := core45_near_five_seed_tail h hS hm4 he4 hb hCore hc hcD
    (by omega : 382 ≤ e) hAProd hBProd hAUse D.large (by rfl : A.length + B.length = 5) hCount
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hSeeds : (A ++ B).prod ∣ ∏ p ∈ T, p := by
    rw [List.prod_append, hAProd, hBProd]
    exact (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  obtain ⟨R⟩ := five_seed_representatives hTail hPrime hSeeds
  have hUPos (p : ℕ) (hp : p ∈ U) : 0 < p := (hPrime p (hTail.prefix_subset hp)).pos
  have hProdPos : 0 < ∏ p ∈ U, p := Finset.prod_pos hUPos
  have hCofactor (d : ℕ) (hd : d ∈ [R.du,R.dv,R.dx,R.dy,R.dz]) : d ≤ 10 ^ 266 :=
    (Nat.le_of_dvd hProdPos (R.cofactor_dvd d hd)).trans hTail.prefix_prod
  have hJoint : R.dx * R.dy * R.dz ≤ 10 ^ 266 :=
    (Nat.le_of_dvd hProdPos R.eleven_cofactor_prod_dvd).trans hTail.prefix_prod
  have hEleven := three_eleven_successor_weights
    (R.cofactor_pos _ (by simp)) (R.cofactor_pos _ (by simp)) (R.cofactor_pos _ (by simp)) hJoint
    (by simpa only [R.x_eq] using D.residue D.a (by simp))
    (by simpa only [R.y_eq] using D.residue D.b (by simp))
    (by simpa only [R.z_eq] using D.residue D.c (by simp))
  change w R.x + w R.y + w R.z ≤ 262 at hEleven
  obtain ⟨i, hi, _, hiEq⟩ := hMinus
  obtain ⟨j, hj, _, hjEq⟩ := hPlus
  have hD : i * R.du ≤ 5 * 10 ^ 266 := Nat.mul_le_mul hi (hCofactor _ (by simp))
  have hE : j * R.dv ≤ 5 * 10 ^ 266 := Nat.mul_le_mul hj (hCofactor _ (by simp))
  have huRaw : (2 : ℕ) ^ s + 1 - 2 ^ ((s + 1) / 2) = R.u * (i * R.du) := by
    calc
      _ = i * a := hiEq
      _ = i * (R.u * R.du) := congrArg (i * ·) R.u_eq
      _ = _ := by ac_rfl
  have hvRaw : (2 : ℕ) ^ s + 1 + 2 ^ ((s + 1) / 2) = R.v * (j * R.dv) := by
    calc
      _ = j * f := hjEq
      _ = j * (R.v * R.dv) := congrArg (j * ·) R.v_eq
      _ = _ := by ac_rfl
  have hSophie := sophie_joint_successor_weight hsOdd hsLo hD hE huRaw hvRaw
  have huHi : R.u ≤ 2 ^ (s + 1) :=
    (Nat.le_of_dvd (hALarge a (by simp [A])).pos ⟨R.du, R.u_eq⟩).trans haHi
  have hvHi : R.v ≤ 2 ^ (s + 1) :=
    (Nat.le_of_dvd (hALarge f (by simp [A])).pos ⟨R.dv, R.v_eq⟩).trans hfHi
  have hPrefix := eleven_ten_prefix_weight_le_259 hTail.prefix_card hUPos hTail.prefix_prod
  change (∑ p ∈ U, w p) ≤ 259 at hPrefix
  have hCoreWeight := core45_eleven_successor_weight_le hb
  change (∑ p ∈ C, w p) ≤ 80 at hCoreWeight
  have hEWeight := core45_eleven_weight_eq hP hBalance hm4 he4
  change e = ∑ p ∈ P, w p at hEWeight
  rw [← Finset.sum_sdiff hCP] at hEWeight
  change e = (∑ p ∈ T, w p) + ∑ p ∈ C, w p at hEWeight
  rw [← Finset.sum_sdiff hTail.prefix_subset, R.tail_sum w] at hEWeight
  let k := (∑ p ∈ U, w p) + (∑ p ∈ C, w p) + (w R.x + w R.y + w R.z)
  have hVal : e = w r + (w R.u + w R.v) + k := by dsimp only [k]; omega
  have hk : k ≤ 602 := by dsimp only [k]; omega
  have hrTwo : (2 : ℕ) ^ (2 * s - 1227) ∣ r + 1 := by
    rw [hmEq]
    exact two_pow_dvd_of_binary_weight hTail.nonseed_weight
  have hrLarge : (11 : ℕ) ^ (e - 750) ≤ r + 1 :=
    near_five_joint_nonseed_bound hsLo (by omega : 750 ≤ e) hVal hk hrTwo huHi hvHi hSophie
  obtain ⟨z, hz, hzDvd, _, hrLe⟩ :=
    core45_near_five_blocks_eleven_supplier h hS hm4 he4 hb hCore hAProd hALarge
      (by simp [A] : 2 ≤ A.length) hTail
  have hzT : z ∈ T := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz).1
  obtain ⟨d, hd, hzd⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp (hPrime z hzT))).mp hzDvd
  have hzHi : z ≤ (11 : ℕ) ^ (e - 751) :=
    (Nat.le_of_dvd (D.large d hd).pos hzd).trans (D.bound d hd)
  have hLess : (11 : ℕ) ^ (e - 751) < 11 ^ (e - 750) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  exact hLess.not_ge (hrLarge.trans (hrLe.trans hzHi))

/-- Both half-indices are prime powers, with exponent sum at most three,
in the close-prime profiles at the sixteen-exterior cap. -/
theorem core45_near_sixteen_half_index_power_sum_three {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let s := padicValNat 2 n / 2
    let t := n.factorization 11 / 2
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      ∃ p q a d : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ a ∧ 1 ≤ d ∧ a + d ≤ 3 ∧
        s = p ^ a ∧ t = q ^ d := by
  intro P s t hCount
  let e := n.factorization 11
  let T := P \ coreWith2179742219647188991 b
  let Y := (1 + 11 ^ e) / 122
  have heEq : e = 2 * t := by dsimp only [e, t]; omega
  rcases core45_near_sixteen_refined_half_index_cases h hS hm4 he4 hb hCore hc hcD hCount with
    hSmall | ⟨_, hCube, _⟩ | ⟨_, ⟨q, z, hqBase, hz, hqz, hSplit⟩, _⟩
  · exact hSmall
  · have hCases : ∃ q : ℕ, (q = 191 ∨ q = 193) ∧ t = q ^ 3 := by
      rcases hCube with h191 | h193
      · exact ⟨191, Or.inl rfl, h191⟩
      · exact ⟨193, Or.inr rfl, h193⟩
    obtain ⟨q, hq, htq⟩ := hCases
    have heq : e = 2 * q ^ 3 := heEq.trans (congrArg (2 * ·) htq)
    have heHi : 751 ≤ e := by rcases hq with rfl | rfl <;> rw [heq] <;> decide
    obtain ⟨D⟩ : Nonempty (NearElevenBlocks e) := by
      rw [heq]
      exact eleven_cube_block_data hq
    exact (core45_near_sixteen_impossible_of_three_eleven_blocks h hS hm4 he4 hb hCore hc hcD
      heHi D hCount).elim
  · have hq : q.Prime := by rcases hqBase with rfl | rfl <;> decide
    have hqLo : 191 ≤ q := by omega
    have hzDvd : z ∣ t := by
      change z ∣ n.factorization 11 / 2
      rw [hSplit]
      exact dvd_mul_left z q
    have h13 := core45_thirteen_not_dvd h hS hm4 he4 hb hCore
    have hPerfect : Erdos1052ElevenExponentExclusions.ProductPerfect n := ⟨prod_eq_two_mul h, h.2⟩
    have hzLo := Erdos1052ElevenExponentExclusions.eleven_half_prime_dvd_ge_191
      hPerfect hS he4 hm4 h13 hz hzDvd
    have hqOdd := hq.odd_of_ne_two (by omega)
    have hzOdd := hz.odd_of_ne_two (by omega)
    have hCoprime : q.Coprime z := (Nat.coprime_primes hq hz).mpr hqz
    have heSplit : e = 2 * (q * z) := heEq.trans (congrArg (2 * ·) hSplit)
    have heHi : 751 ≤ e := by
      have hLo := Nat.mul_le_mul hqLo hzLo
      omega
    have hYDiv : Y ∣ ∏ p ∈ T, p :=
      (dvd_mul_left _ _).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
    have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
      (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
    have hNo2 : ¬ 2 ∣ Y := fun hDiv =>
      (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp
        (mem_of_prime_dvd_prime_product hPrime Nat.prime_two (hDiv.trans hYDiv))).1).1).1 rfl
    have hNo61 : ¬ 61 ∣ Y := by
      intro hDiv
      have h61T := mem_of_prime_dvd_prime_product hPrime (by decide : Nat.Prime 61) (hDiv.trans hYDiv)
      have h61C : ∀ b ∈ partners, 61 ∈ coreWith2179742219647188991 b := by decide +kernel
      exact (Finset.mem_sdiff.mp h61T).2 (h61C b hb)
    obtain ⟨D⟩ : Nonempty (NearElevenBlocks e) := by
      rw [heSplit]
      exact coprime_eleven_block_data hqOdd hzOdd hqLo hzLo hCoprime
        (heSplit ▸ hNo2 : _) (heSplit ▸ hNo61 : _)
    exact (core45_near_sixteen_impossible_of_three_eleven_blocks h hS hm4 he4 hb hCore hc hcD
      heHi D hCount).elim

#print axioms core45_near_sixteen_impossible_of_three_eleven_blocks
#print axioms core45_near_sixteen_half_index_power_sum_three

end OMA.Erdos1052Z11NearSixteenNoFiveBlocks
