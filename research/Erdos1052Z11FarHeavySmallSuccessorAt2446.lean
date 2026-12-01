import Erdos1052Z11FarFirstSmallBinarySources
import Erdos1052Z11SupportedSieveAfterCore38
import Erdos1052Z11BinaryHalfModEight
import Erdos1052Z11CompositeSeedBlocksThrough1294
import Erdos1052Z11LargeNonseedAtFourteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarHeavySmallSuccessorAt2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

private theorem odd_part_le_of_successor_eq {q a x k : ℕ} (hQ : q ≤ 10 ^ 45)
    (hEq : q + 1 = 2 ^ a * x) (hk : k ≤ a) : x ≤ (10 ^ 45 + 1) / 2 ^ k := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide) : 0 < (2 : ℕ) ^ k)).mpr
  calc
    _ ≤ x * 2 ^ a := Nat.mul_le_mul_left x (Nat.pow_le_pow_right (by decide) hk)
    _ = q + 1 := (Nat.mul_comm _ _).trans hEq.symm
    _ ≤ _ := Nat.succ_le_succ hQ

private def highWeightCandidate (a j : ℕ) : ℕ := 2 ^ a * 11 ^ j - 1

private theorem high_weight_candidate_not_prime {a j : ℕ}
    (haLo : 142 ≤ a) (haHi : a ≤ 149) (hj : j ≤ 2)
    (hHi : highWeightCandidate a j ≤ 10 ^ 45) (hMod : highWeightCandidate a j % 3 = 1) :
    ¬ (highWeightCandidate a j).Prime := by
  have hChecked : ∀ k ∈ List.range' 142 8, ∀ l ∈ List.range 3,
      highWeightCandidate k l ≤ 10 ^ 45 → highWeightCandidate k l % 3 = 1 →
      (k = 149 ∧ l = 0) ∨ ∃ d ∈ ([7, 23, 5, 31, 1559] : List ℕ),
        1 < d ∧ d < highWeightCandidate k l ∧ d ∣ highWeightCandidate k l := by
    decide +kernel
  have hA : a ∈ List.range' 142 8 := List.mem_range'_1.mpr ⟨haLo, Nat.lt_succ_of_le haHi⟩
  have hJ : j ∈ List.range 3 := List.mem_range.mpr (Nat.lt_succ_of_le hj)
  rcases hChecked a hA j hJ hHi hMod with ⟨rfl, rfl⟩ | ⟨d, _, hdLo, hdHi, hdDvd⟩
  · have hFermat : FermatCheck (highWeightCandidate 149 0) 3 150 := by
      unfold FermatCheck
      decide +kernel
    exact not_prime_of_fermat_check (by decide) (by decide +kernel) hFermat
  · intro hPrime
    rcases (Nat.dvd_prime hPrime).mp hdDvd with hOne | hSelf <;> omega

/-- A far exterior prime with a large binary successor weight has only
free core factors in the odd part. Its weight is at most 141. -/
theorem core45_far_heavy_small_successor {n b q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let a := padicValNat 2 (q + 1)
    q ∈ T → q ≤ 10 ^ 45 → 84 ≤ a →
      a ≤ 141 ∧ ∃ (j : ℕ) (F : Finset ℕ), j ≤ 18 ∧ F ⊆ free b ∧ F.card ≤ 2 ∧
        q + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let a := padicValNat 2 (q + 1)
  change q ∈ T → q ≤ 10 ^ 45 → 84 ≤ a →
    a ≤ 141 ∧ ∃ (j : ℕ) (F : Finset ℕ), j ≤ 18 ∧ F ⊆ free b ∧ F.card ≤ 2 ∧
      q + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d
  intro hqT hqHi ha
  let K := (q + 1) / 2 ^ a
  have hEq : q + 1 = 2 ^ a * K :=
    (Nat.mul_div_cancel' (show (2 : ℕ) ^ a ∣ q + 1 from pow_padicValNat_dvd)).symm
  have hKPos : 0 < K := Nat.pos_of_ne_zero fun hZero =>
    Nat.succ_ne_zero q (by simpa only [hZero, mul_zero] using hEq)
  have hKCap : K ≤ 51698788284564229679 :=
    (odd_part_le_of_successor_eq hqHi hEq ha).trans (by decide +kernel)
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hqT
  have hFactors (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11)
      (hpSucc : p ∣ q + 1) : p ∈ C := by
    have hpP := (facts hP (supported_eleven (e := n.factorization 11)) E).1
      p hp hp2 (by simpa using hp11) q hqP hpSucc
    by_contra hpOut
    have hpFloor := far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent p
      (Finset.mem_sdiff.mpr ⟨hpP, hpOut⟩)
    rw [hEq] at hpSucc
    have hpK := (hp.dvd_mul.mp hpSucc).resolve_left fun hpPow =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpPow))
    have hpLe := Nat.le_of_dvd hKPos hpK
    omega
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  obtain ⟨a₀, j, _, F, hF, hShape⟩ :=
    successor_shape_for_core hP E hm4 he4 hCP hFree hNoEleven hCover hqP hqOut hFactors
  let A := ∏ p ∈ F, p
  have hPrime (p : ℕ) (hp : p ∈ F) : p.Prime ∧ p ≠ 2 := hP p (hCP (hFree (hF hp)))
  have hAPos : 0 < A := Finset.prod_pos fun p hp => (hPrime p hp).1.pos
  have hOddA : ¬ (2 : ℕ) ∣ A := by
    apply Nat.prime_two.prime.not_dvd_finsetProd
    intro p hp hp2
    exact (hPrime p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hPrime p hp).1).mp hp2).symm
  have hOddEleven : ¬ (2 : ℕ) ∣ 11 ^ j := fun hDiv =>
    (by decide : ¬ (2 : ℕ) ∣ 11) (Nat.prime_two.dvd_of_dvd_pow hDiv)
  have hOddPart : ¬ (2 : ℕ) ∣ 11 ^ j * A := fun hDiv =>
    (Nat.prime_two.dvd_mul.mp hDiv).elim hOddEleven hOddA
  have hElevenPos : 0 < (11 : ℕ) ^ j := Nat.pow_pos (by decide)
  have hShape' : q + 1 = 2 ^ a₀ * (11 ^ j * A) := by
    simpa only [A, Nat.mul_assoc] using hShape
  have hTwoPos : 0 < (2 : ℕ) ^ a₀ := Nat.pow_pos (by decide)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have haEq : a = a₀ := by
    dsimp only [a]
    rw [hShape', padicValNat.mul hTwoPos.ne' (Nat.mul_pos hElevenPos hAPos).ne',
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hOddPart, add_zero]
  have hKShape : K = 11 ^ j * A := Nat.eq_of_mul_eq_mul_left hTwoPos (by
    rw [haEq] at hEq
    exact hEq.symm.trans hShape')
  have hElevenLe : (11 : ℕ) ^ j ≤ K := by
    rw [hKShape]
    exact Nat.le_mul_of_pos_right _ hAPos
  have hALe : A ≤ K := by
    rw [hKShape]
    exact Nat.le_mul_of_pos_left _ hElevenPos
  have hAFloor : (907039141 : ℕ) ^ F.card ≤ A := by
    change (907039141 : ℕ) ^ F.card ≤ ∏ p ∈ F, p
    rw [← Finset.prod_const (s := F)]
    exact Finset.prod_le_prod' fun p hp => free_lower b hb p (hF hp)
  have hj : j ≤ 18 := by
    by_contra! hLarge
    have hLower : (11 : ℕ) ^ 19 ≤ K :=
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hLarge)).trans hElevenLe
    exact (by decide +kernel : ¬ (11 : ℕ) ^ 19 ≤ 51698788284564229679) (hLower.trans hKCap)
  have hFCard : F.card ≤ 2 := by
    by_contra! hLarge
    have hLower : (907039141 : ℕ) ^ 3 ≤ K :=
      ((Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hLarge)).trans hAFloor).trans hALe
    exact (by decide +kernel : ¬ (907039141 : ℕ) ^ 3 ≤ 51698788284564229679) (hLower.trans hKCap)
  have haCap : a ≤ 141 := by
    by_contra! hLarge
    have haHi : a ≤ 149 := binary_weight_le_of_bound (Nat.lt_succ_of_le hqHi) (by decide +kernel)
    have hKSmall : K ≤ 179 :=
      (odd_part_le_of_successor_eq hqHi hEq (Nat.succ_le_of_lt hLarge)).trans (by decide +kernel)
    have hEmpty : F = ∅ := by
      by_contra hNonempty
      have hCardPos : 1 ≤ F.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hNonempty)
      have hLower : (907039141 : ℕ) ^ 1 ≤ K :=
        ((Nat.pow_le_pow_right (by decide) hCardPos).trans hAFloor).trans hALe
      exact (by decide : ¬ (907039141 : ℕ) ^ 1 ≤ 179) (hLower.trans hKSmall)
    have hjSmall : j ≤ 2 := by
      by_contra! hjLarge
      have hLower : (11 : ℕ) ^ 3 ≤ K :=
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hjLarge)).trans hElevenLe
      exact (by decide : ¬ (11 : ℕ) ^ 3 ≤ 179) (hLower.trans hKSmall)
    have hAOne : A = 1 := by simp only [A, hEmpty, Finset.prod_empty]
    have hNumerator : q + 1 = 2 ^ a * 11 ^ j := by rw [hEq, hKShape, hAOne, Nat.mul_one]
    have hValue : q = highWeightCandidate a j := by unfold highWeightCandidate; omega
    have hMod := core45_exterior_mod_three h hS hm4 hb hCore q hqT
    rw [hValue] at hqHi hMod
    exact high_weight_candidate_not_prime (Nat.succ_le_of_lt hLarge) haHi hjSmall hqHi hMod
      (hValue ▸ (hP q hqP).1)
  refine ⟨haCap, j, F, hj, hF, hFCard, ?_⟩
  simpa only [A, Nat.mul_assoc, hKShape] using hEq

#print axioms core45_far_heavy_small_successor

end OMA.Erdos1052Z11FarHeavySmallSuccessorAt2446
