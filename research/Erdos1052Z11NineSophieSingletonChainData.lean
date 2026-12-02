import Erdos1052Z11NineCleanSophieBlock
import Erdos1052Z11NineJointSuccessorSupport
import Erdos1052Z11NineSophieCompanionBinaryResidue
import Erdos1052Z11NineSophieBinaryFactorCounts
import Erdos1052Z11NineSophieExtendedResiduesForThree
import Erdos1052Z11NineTenLargeBinaryCapsAllEleven
import Erdos1052Z11NineExtendedBinaryRemainingWindow
import Erdos1052Z11FarNineBinaryRemainingWindow
import Erdos1052Z11Core45SeedSmallOrders
import Erdos1052Z11ExteriorBinaryBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieSingletonChainData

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
  (divisor_prime_factors_of_prime_product low_eleven_prime_factor_of_sophie_residue raw_sophie_block_scale)
open OMA.Erdos1052Z11NineSophieExtendedResiduesForThree (sophie_three_half_index_avoids_raw_residue)
open OMA.Erdos1052Z11NineSophieBinaryFactorCounts (normalized_sophie_prime_factor_partition)
open OMA.Erdos1052Z11NineCleanSophieBlock (core45_nine_clean_sophie_block_card)
open OMA.Erdos1052Z11NineSophieCompanionBinaryResidue (nine_sophie_companion_binary_residue)
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

/-- With four binary factors, the sole supplier is itself a normalized Sophie block
and its successor has eleven weight at most three. -/
theorem core45_nine_sophie_singleton_of_unique_supplier {n b p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun q => 10 ^ 45 < q)
    let m := padicValNat 2 n
    let u := m / 2
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun q => q ∣ X)
    let C (x : ℕ) := G.filter (fun q => q ∣ x + 1)
    let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
    T.card ≤ 20 → G.card = 9 → B.card = 4 → 8314 ≤ m → p ∈ B →
      (∀ x ∈ B, x ≠ p → C x = ∅) →
      ∃ sign : Bool, Q sign = p ∧ (Q sign).Prime ∧ padicValNat 11 (p + 1) ≤ 3 := by
  intro P T G m u X B C Q hCount hNine hFourB hmLo hp hOther
  change m % 4 = 2 at hm4
  have hmHi := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).1
  change m ≤ (if G.card = 9 then 213670 else 394346) at hmHi
  rw [if_pos hNine] at hmHi
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have huLo : 4157 ≤ u := by dsimp only [u]; omega
  have huHi : u ≤ 106835 := by dsimp only [u]; omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huEnough : 2503 ≤ u := by omega
  have hProduct : (∏ q ∈ B, q) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hBP : B ⊆ P :=
    (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hPrimes (q : ℕ) (hq : q ∈ B) : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hBP hq)))
  have hpPrime := hPrimes p hp
  obtain ⟨hBlocks, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  obtain ⟨hDisjoint, hSum⟩ := normalized_sophie_prime_factor_partition huOdd huEnough hPrimes hProduct
  have hQPos (sign : Bool) : 0 < Q sign := by
    cases sign
    · exact Nat.zero_lt_of_lt hMinus
    · exact Nat.zero_lt_of_lt hPlus
  have hpBoth : p ∣ plusBlock u * minusBlock u := by
    rw [hBlocks, ← hProduct]
    exact Finset.dvd_prod_of_mem id hp
  have hDivCase : ∃ sign, p ∣ Q sign := by
    rcases hpPrime.dvd_mul.mp hpBoth with hPlusDvd | hMinusDvd
    · exact ⟨true, hPlusDvd⟩
    · exact ⟨false, hMinusDvd⟩
  obtain ⟨sign, hpQ⟩ := hDivCase
  have hpMem : p ∈ (Q sign).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpPrime, hpQ, (hQPos sign).ne'⟩
  have hSep : Disjoint (Q sign).primeFactors (Q (!sign)).primeFactors := by
    cases sign
    · exact hDisjoint.symm
    · exact hDisjoint
  have hClean (x : ℕ) (hx : x ∈ B) (hxQ : x ∣ Q (!sign)) (q : ℕ) (hq : q ∈ G) :
      ¬ q ∣ x + 1 := by
    have hxMem := Nat.mem_primeFactors.mpr ⟨hPrimes x hx, hxQ, (hQPos (!sign)).ne'⟩
    have hxNe : x ≠ p := fun hEq => Finset.disjoint_left.mp hSep hpMem (hEq ▸ hxMem)
    intro hDvd
    have hChild : q ∈ C x := Finset.mem_filter.mpr ⟨hq, hDvd⟩
    rw [hOther x hx hxNe] at hChild
    exact Finset.notMem_empty _ hChild
  have hThreeClean : 3 ≤ (Q (!sign)).primeFactors.card :=
    core45_nine_clean_sophie_block_card h hS hm4 he4 hb hCore (!sign) hCount hNine hmLo hClean
  have hPositive : 0 < (Q sign).primeFactors.card := Finset.card_pos.mpr ⟨p, hpMem⟩
  have hTotal : (Q sign).primeFactors.card + (Q (!sign)).primeFactors.card = B.card := by
    cases sign
    · exact (Nat.add_comm _ _).trans hSum
    · exact hSum
  have hOne : (Q sign).primeFactors.card = 1 := by omega
  have hDivBlock : Q sign ∣ ∏ q ∈ B, q := by
    rw [hProduct, ← hBlocks]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hFactors : (Q sign).primeFactors = {p} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hpMem) (by simp [hOne])).symm
  have hBlockProduct := (divisor_prime_factors_of_prime_product hPrimes hDivBlock).2
  rw [hFactors, Finset.prod_singleton] at hBlockProduct
  have hQ : Q sign = p := hBlockProduct.symm
  have hIndex := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have hLowResidue := sophie_three_half_index_avoids_raw_residue hIndex huLo huHi huOdd sign
  obtain ⟨q, hqB, hqDvd, hqLow⟩ :=
    low_eleven_prime_factor_of_sophie_residue huOdd huEnough hProduct hPrimes sign hLowResidue
  change q ∣ Q sign at hqDvd
  rw [hQ] at hqDvd
  have hEq := (Nat.prime_dvd_prime_iff_eq (hPrimes q hqB) hpPrime).mp hqDvd
  exact ⟨sign, hQ, hBlockProduct ▸ hpPrime, hEq ▸ hqLow⟩

/-- Extract the three chain formulas from a single joint family of successor
factorizations. Other members of the family can share the same cofactor budget. -/
theorem sophie_singleton_chain_forms_of_joint_support {I : Finset ℕ} {p t v : ℕ}
    (exp : ℕ → ℕ) (S C : ℕ → Finset ℕ)
    (hpI : p ∈ I) (htI : t ∈ I) (hvI : v ∈ I)
    (hpWeight : padicValNat 2 (p + 1) = 1) (hpLow : padicValNat 11 (p + 1) ≤ 3)
    (hCp : C p = {t}) (hCt : C t = {v}) (hCv : C v = ∅)
    (hEach : ∀ x ∈ I, x + 1 = 2 ^ (padicValNat 2 (x + 1)) * 11 ^ (exp x) *
      (∏ q ∈ S x, q) * (∏ q ∈ C x, q)) :
    let D := ∏ q ∈ S p, q
    let F := ∏ q ∈ S t, q
    let J := ∏ q ∈ S v, q
    exp p ≤ 3 ∧ 0 < D ∧ 0 < F ∧ 0 < J ∧
      p + 1 = 2 * 11 ^ (exp p) * D * t ∧
      t + 1 = 2 ^ (padicValNat 2 (t + 1)) * 11 ^ (exp t) * F * v ∧
      v + 1 = 2 ^ (padicValNat 2 (v + 1)) * 11 ^ (exp v) * J := by
  intro D F J
  have hpShape := hEach p hpI
  have htShape := hEach t htI
  have hvShape := hEach v hvI
  change p + 1 = 2 ^ (padicValNat 2 (p + 1)) * 11 ^ (exp p) * D * (∏ q ∈ C p, q) at hpShape
  change t + 1 = 2 ^ (padicValNat 2 (t + 1)) * 11 ^ (exp t) * F * (∏ q ∈ C t, q) at htShape
  change v + 1 = 2 ^ (padicValNat 2 (v + 1)) * 11 ^ (exp v) * J * (∏ q ∈ C v, q) at hvShape
  rw [hpWeight, pow_one, hCp, Finset.prod_singleton] at hpShape
  rw [hCt, Finset.prod_singleton] at htShape
  rw [hCv, Finset.prod_empty, mul_one] at hvShape
  have hD : 0 < D := Nat.pos_of_ne_zero fun hZero =>
    Nat.succ_ne_zero p (by simpa only [hZero, mul_zero, zero_mul] using hpShape)
  have hF : 0 < F := Nat.pos_of_ne_zero fun hZero =>
    Nat.succ_ne_zero t (by simpa only [hZero, mul_zero, zero_mul] using htShape)
  have hJ : 0 < J := Nat.pos_of_ne_zero fun hZero =>
    Nat.succ_ne_zero v (by simpa only [hZero, mul_zero, zero_mul] using hvShape)
  have hpDvd : (11 : ℕ) ^ (exp p) ∣ p + 1 := ⟨2 * D * t, by rw [hpShape]; ac_rfl⟩
  have hj : exp p ≤ 3 :=
    ((Nat.pow_dvd_iff_le_padicValNat (p := 11) (k := exp p) (by decide) (Nat.succ_ne_zero p)).mp
      hpDvd).trans hpLow
  exact ⟨hj, hD, hF, hJ, hpShape, htShape, hvShape⟩

/-- A two-step chain from the sole binary supplier has a singleton block and a
joint ordinary cofactor bound for its three successors. -/
theorem core45_nine_sophie_singleton_chain_data {n b p t v : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun q => 10 ^ 45 < q)
    let m := padicValNat 2 n
    let u := m / 2
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun q => q ∣ X)
    let C (x : ℕ) := G.filter (fun q => q ∣ x + 1)
    let R (sign : Bool) := if sign then sophiePlus u else sophieMinus u
    let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
    T.card ≤ 20 → G.card = 9 → B.card = 4 → 19646 ≤ m → p ∈ B →
      C p = {t} → C t = {v} → C v = ∅ → (∀ x ∈ B, x ≠ p → C x = ∅) →
      ∃ sign : Bool, (Q sign).Prime ∧ ∃ c j k l D F J : ℕ,
        R sign = c * p ∧ (c = 1 ∨ c = 5) ∧ (2 : ℕ) ^ (u - 1) ≤ R sign ∧
        j ≤ 3 ∧ 0 < D ∧ 0 < F ∧ 0 < J ∧ 0 < v ∧ D * F * J ≤ 10 ^ 508 ∧
        p + 1 = 2 * 11 ^ j * D * t ∧
        t + 1 = 2 ^ (padicValNat 2 (t + 1)) * 11 ^ k * F * v ∧
        v + 1 = 2 ^ (padicValNat 2 (v + 1)) * 11 ^ l * J := by
  intro P T G m u X B C R Q hCount hNine hFourB hmLo hp hCp hCt hCv hOther
  obtain ⟨sign, hQ, hQPrime, hpLow⟩ := core45_nine_sophie_singleton_of_unique_supplier
    h hS hm4 he4 hb hCore hCount hNine hFourB (show 8314 ≤ m by omega) hp hOther
  change Q sign = p at hQ
  change m % 4 = 2 at hm4
  have huLo : 9823 ≤ u := by dsimp only [u]; omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  obtain ⟨c, hc, hRaw⟩ := raw_sophie_block_scale huOdd sign
  change R sign = c * Q sign at hRaw
  rw [hQ] at hRaw
  have hSize : (2 : ℕ) ^ (u - 1) ≤ R sign := (nine_sophie_companion_binary_residue huLo sign).1
  have hpG : p ∈ G := Finset.mem_of_mem_filter _ hp
  have htG : t ∈ G := Finset.mem_of_mem_filter _ (hCp.symm ▸ Finset.mem_singleton_self t : t ∈ C p)
  have hvG : v ∈ G := Finset.mem_of_mem_filter _ (hCt.symm ▸ Finset.mem_singleton_self v : v ∈ C t)
  have htNeV : t ≠ v := by
    intro hEq
    rw [hEq, hCv] at hCt
    simp at hCt
  have hpNeV : p ≠ v := by
    intro hEq
    rw [hEq, hCv] at hCp
    simp at hCp
  have hpNeT : p ≠ t := by
    intro hEq
    rw [hEq, hCt] at hCp
    exact htNeV (Finset.singleton_inj.mp hCp).symm
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hGPrime (x : ℕ) (hx : x ∈ G) : x.Prime ∧ x ≠ 2 := by
    obtain ⟨hTwo, hPrimeFactor⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_filter _ (hGP hx))
    exact ⟨Nat.prime_of_mem_primeFactors hPrimeFactor, hTwo⟩
  have hpSeed : p ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hpWeight := binary_weight_of_even_seed (hGPrime p hpG).1 (hGPrime p hpG).2
    (show m % 2 = 0 by omega) hpSeed
  let I : Finset ℕ := {p, t, v}
  have hI : I ⊆ G := Finset.insert_subset hpG
    (Finset.insert_subset htG (Finset.singleton_subset_iff.mpr hvG))
  obtain ⟨exp, S, hShape, hCap⟩ :=
    core45_nine_joint_successor_support h hS hm4 he4 hb hCore hCount hNine hI
  let D := ∏ q ∈ S p, q
  let F := ∏ q ∈ S t, q
  let J := ∏ q ∈ S v, q
  obtain ⟨hj, hD, hF, hJ, hpShape, htShape, hvShape⟩ :=
    sophie_singleton_chain_forms_of_joint_support (I := I) exp S C
      (by simp [I]) (by simp [I]) (by simp [I]) hpWeight hpLow hCp hCt hCv
      (fun x hx => (hShape x hx).2.2)
  have hpOutside : p ∉ ({t, v} : Finset ℕ) := by simp [hpNeT, hpNeV]
  change (∏ x ∈ I, ∏ q ∈ S x, q) ≤ 10 ^ 508 at hCap
  rw [show I = {p, t, v} from rfl, Finset.prod_insert hpOutside, Finset.prod_pair htNeV,
    ← Nat.mul_assoc] at hCap
  change D * F * J ≤ 10 ^ 508 at hCap
  exact ⟨sign, hQPrime, c, exp p, exp t, exp v, D, F, J, hRaw, hc, hSize, hj, hD, hF, hJ,
    (hGPrime v hvG).1.pos, hCap, hpShape, htShape, hvShape⟩

#print axioms core45_nine_sophie_singleton_of_unique_supplier
#print axioms sophie_singleton_chain_forms_of_joint_support
#print axioms core45_nine_sophie_singleton_chain_data

end OMA.Erdos1052Z11NineSophieSingletonChainData
