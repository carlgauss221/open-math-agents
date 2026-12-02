import Erdos1052Z11NineJointSuccessorSupport
import Erdos1052Z11NineTenLargeBinaryCapsAllEleven
import Erdos1052Z11FarNineBinaryRemainingWindow
import Erdos1052Z11NineSophieBinaryFactorCounts
import Erdos1052Z11NineSophieExtendedResiduesForThree
import Erdos1052Z11NineSophieSingletonHalfIndexCap
import Erdos1052Z11NineSophieEarlySingletonResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieEarlySingletonCap

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open OMA.Erdos1052Z11NineSophieLowElevenFactor
  (raw_sophie_block_scale divisor_prime_factors_of_prime_product low_eleven_prime_factor_of_sophie_residue)
open OMA.Erdos1052Z11NineSophieExtendedResiduesForThree (sophie_three_half_index_avoids_raw_residue)
open OMA.Erdos1052Z11NineSophieBinaryFactorCounts (sophie_element_below_block)
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open OMA.Erdos1052Z11NineSophieSingletonHalfIndexCap (sophie_singleton_half_index_le_5135)
open OMA.Erdos1052Z11NineSophieEarlySingletonResidues (sophie_early_singleton_residue_gap)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private sophie_shift_le from Erdos1052Z11NestedSophieDivisibility

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 12000

private theorem raw_sophie_binary_residue {u : ℕ} (huLo : 4157 ≤ u) (sign : Bool) :
    (if sign then sophiePlus u else sophieMinus u) % 2 ^ 1711 = 1 := by
  let M : ℕ := 2 ^ 1711
  have hTop : (2 : ℕ) ^ u ≡ 0 [MOD M] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega : 1711 ≤ u))
  have hMid : (2 : ℕ) ^ ((u + 1) / 2) ≡ 0 [MOD M] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega : 1711 ≤ (u + 1) / 2))
  have hBase : (2 : ℕ) ^ u + 1 ≡ 1 [MOD M] := by
    simpa only [zero_add] using hTop.add_right 1
  have hOne : 1 % M = 1 := by decide +kernel
  cases sign
  · change sophieMinus u % M = 1
    have hSum : sophieMinus u + 2 ^ ((u + 1) / 2) = (2 : ℕ) ^ u + 1 :=
      Nat.sub_add_cancel (sophie_shift_le u)
    have hShifted : sophieMinus u + 2 ^ ((u + 1) / 2) ≡ 1 + 2 ^ ((u + 1) / 2) [MOD M] := by
      rw [hSum]
      exact hBase.trans (by simpa only [Nat.add_zero] using hMid.symm.add_left 1)
    have hResidue : sophieMinus u % M = 1 % M := Nat.ModEq.add_right_cancel' _ hShifted
    exact hResidue.trans hOne
  · change sophiePlus u % M = 1
    have hCong : sophiePlus u ≡ 1 [MOD M] := by
      simpa only [sophiePlus, Nat.add_zero] using hBase.add hMid
    exact (show sophiePlus u % M = 1 % M from hCong).trans hOne

/-- A singleton block supplying a terminal large prime bounds the binary half-index. -/
theorem core45_nine_sophie_early_singleton_cap {n b p t : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (sign : Bool) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun q => 10 ^ 45 < q)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun q => q ∣ X)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let Q (sign : Bool) := if sign then plusBlock (m / 2) else minusBlock (m / 2)
    T.card ≤ 20 → G.card = 9 → 8314 ≤ m → p ∈ B → p ∈ (Q sign).primeFactors →
      C p = {t} → C t = ∅ → (Q sign).primeFactors.card = 1 → m / 2 ≤ 5135 := by
  intro P T G m X B C Q hCount hNine hmLo hpB hpFactor hpC htC hOne
  let u := m / 2
  let R := if sign then sophiePlus u else sophieMinus u
  change m % 4 = 2 at hm4
  have hmHi := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).1
  change m ≤ (if G.card = 9 then 213670 else 394346) at hmHi
  rw [if_pos hNine] at hmHi
  have huLo : 4157 ≤ u := by dsimp only [u]; omega
  have huHi : u ≤ 106835 := by dsimp only [u]; omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huEnough : 2503 ≤ u := by omega
  have hmEven : m % 2 = 0 := by omega
  have hDouble : 2 * u = m := by dsimp only [u]; omega
  have hProduct : (∏ q ∈ B, q) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hDouble]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBP : B ⊆ P := (Finset.filter_subset _ _).trans hGP
  have hPrimes (q : ℕ) (hq : q ∈ B) : q.Prime := (hP q (hBP hq)).1
  have hpPrime := hPrimes p hpB
  have hpG : p ∈ G := Finset.mem_of_mem_filter _ hpB
  have hpSeed : p ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hpB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hpWeight := binary_weight_of_even_seed hpPrime (hP p (hBP hpB)).2 hmEven hpSeed
  have htMem : t ∈ C p := hpC.symm ▸ Finset.mem_singleton_self t
  have htG : t ∈ G := Finset.mem_of_mem_filter _ htMem
  have hpNe : p ≠ t := by
    intro hEq
    subst t
    rw [htC] at htMem
    simp at htMem
  have hI : ({p, t} : Finset ℕ) ⊆ G := by
    intro q hq
    rcases (show q = p ∨ q = t from by simpa only [Finset.mem_insert, Finset.mem_singleton] using hq)
      with rfl | rfl
    · exact hpG
    · exact htG
  obtain ⟨j, S, hEach, hCap⟩ :=
    core45_nine_joint_successor_support h hS hm4 he4 hb hCore hCount hNine hI
  let D := ∏ q ∈ S p, q
  let F := ∏ q ∈ S t, q
  have hpShape := (hEach p (Finset.mem_insert_self p {t})).2.2
  have htShape := (hEach t (Finset.mem_insert_of_mem (Finset.mem_singleton_self t))).2.2
  change p + 1 = 2 ^ (padicValNat 2 (p + 1)) * 11 ^ (j p) * D * ∏ q ∈ C p, q at hpShape
  change t + 1 = 2 ^ (padicValNat 2 (t + 1)) * 11 ^ (j t) * F * ∏ q ∈ C t, q at htShape
  rw [hpWeight, pow_one, hpC, Finset.prod_singleton] at hpShape
  rw [htC, Finset.prod_empty, mul_one] at htShape
  have hDF : D * F ≤ 10 ^ 508 := by
    have hNot : p ∉ ({t} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hpNe
    simpa only [Finset.prod_insert hNot, Finset.prod_singleton, D, F] using hCap
  have hD : 0 < D := Nat.pos_of_ne_zero fun hZero =>
    Nat.succ_ne_zero p (by simpa only [hZero, mul_zero, zero_mul] using hpShape)
  have hF : 0 < F := Nat.pos_of_ne_zero fun hZero =>
    Nat.succ_ne_zero t (by simpa only [hZero, mul_zero] using htShape)
  obtain ⟨hBlocks, _, _⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  have hDvd : Q sign ∣ ∏ q ∈ B, q := by
    rw [hProduct, ← hBlocks]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hPFactors : (Q sign).primeFactors = {p} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hpFactor) (by simp [hOne])).symm
  have hBlockProduct := (divisor_prime_factors_of_prime_product hPrimes hDvd).2
  rw [hPFactors, Finset.prod_singleton] at hBlockProduct
  have hQ : Q sign = p := hBlockProduct.symm
  have hIndex := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have hLowResidue := sophie_three_half_index_avoids_raw_residue hIndex huLo huHi huOdd sign
  obtain ⟨q, hqB, hqDvd, hqLow⟩ :=
    low_eleven_prime_factor_of_sophie_residue huOdd huEnough hProduct hPrimes sign hLowResidue
  change q ∣ Q sign at hqDvd
  rw [hQ] at hqDvd
  have hqp := (Nat.prime_dvd_prime_iff_eq (hPrimes q hqB) hpPrime).mp hqDvd
  have hpLow : padicValNat 11 (p + 1) ≤ 3 := hqp ▸ hqLow
  have hpElevenDvd : (11 : ℕ) ^ (j p) ∣ p + 1 := ⟨2 * D * t, by rw [hpShape]; ac_rfl⟩
  have hj : j p ≤ 3 :=
    ((Nat.pow_dvd_iff_le_padicValNat (p := 11) (k := j p) (by decide) (Nat.succ_ne_zero p)).mp
      hpElevenDvd).trans hpLow
  obtain ⟨c, hc, hRaw⟩ := raw_sophie_block_scale huOdd sign
  change R = c * Q sign at hRaw
  rw [hQ] at hRaw
  let L : ℕ := 2 ^ (u - 1)
  have hNoFive : ¬ 5 ∣ L := fun hDiv =>
    (by decide : ¬ (5 : ℕ) ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hDiv)
  have hSmall : 5 * (L / 5) < L := by
    have hNonzero : L % 5 ≠ 0 := fun hMod => hNoFive (Nat.dvd_of_mod_eq_zero hMod)
    have hDivision := Nat.mod_add_div L 5
    omega
  have hBelow := sophie_element_below_block (by omega : 2 ≤ u) huOdd sign hSmall
  change L / 5 < Q sign at hBelow
  rw [hQ] at hBelow
  have hSize : (2 : ℕ) ^ (u - 1) ≤ 5 * p := by
    simpa only [L, Nat.mul_comm p 5] using
      le_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0 < (5 : ℕ))).mp hBelow)
  exact sophie_singleton_half_index_le_5135 huLo hRaw hc hSize hj hD hF hDF hpShape htShape
    (sophie_early_singleton_residue_gap huLo huHi huOdd sign) (raw_sophie_binary_residue huLo sign)

#print axioms core45_nine_sophie_early_singleton_cap

end OMA.Erdos1052Z11NineSophieEarlySingletonCap
