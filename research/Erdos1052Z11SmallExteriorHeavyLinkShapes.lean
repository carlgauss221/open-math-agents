import Erdos1052Z11ShortSeedHeavySuccessorKernel
import Erdos1052Z11FarSmallBinarySuccessorShapes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallExteriorHeavyLinkShapes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11ShortSeedHeavySuccessorKernel
  (smallLinkCoreFactors)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.Erdos1052Z11FarSmallBinarySuccessorShapes (far_small_binary_successor_shape_of_factors)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free freeList free_data free_lower from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 512

private theorem one_free_factor_of_small_product {b c : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hF : F ⊆ free b)
    (hc : (2 : ℕ) ^ 90 ≤ c) (hCap : c * (∏ u ∈ F, u) ≤ 10 ^ 45 + 1) :
    ∃ f ∈ smallLinkCoreFactors b, (∏ u ∈ F, u) = f ∧ 1 ≤ f := by
  have hLower (u : ℕ) (hu : u ∈ F) : 907039141 ≤ u := free_lower b hb u (hF hu)
  have hCard : F.card ≤ 1 := by
    by_contra! hLarge
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hLarge
    have hBounds : (907039141 : ℕ) ^ 2 ≤ ∏ d ∈ F, d := calc
      _ ≤ u * v := by rw [pow_two]; exact Nat.mul_le_mul (hLower u hu) (hLower v hv)
      _ = ∏ d ∈ ({u, v} : Finset ℕ), d := by rw [Finset.prod_pair huv]
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le'
        (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)) fun _ hd _ => by have := hLower _ hd; omega
    have hNumeric : (2 : ℕ) ^ 90 * 907039141 ^ 2 ≤ 10 ^ 45 + 1 :=
      (Nat.mul_le_mul hc hBounds).trans hCap
    exact (by decide +kernel : ¬ (2 : ℕ) ^ 90 * 907039141 ^ 2 ≤ 10 ^ 45 + 1) hNumeric
  by_cases hEmpty : F = ∅
  · exact ⟨1, List.mem_cons_self, by rw [hEmpty, Finset.prod_empty], le_rfl⟩
  · have hPos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
    obtain ⟨f, hSingle⟩ := Finset.card_eq_one.mp (by omega : F.card = 1)
    have hfF : f ∈ F := hSingle.symm ▸ Finset.mem_singleton_self f
    have hf : f ∈ freeList b := List.mem_toFinset.mp (hF hfF)
    exact ⟨f, List.mem_cons_of_mem _ hf, by rw [hSingle, Finset.prod_singleton], by have := hLower f hfF; omega⟩

private theorem factors_in_core_of_scaled_dvd {q c n b : ℕ} {P : Finset ℕ}
    (qP : q ∈ P) (hFloor : ∀ u ∈ P \ coreWith2179742219647188991 b, 25364273089539473407 ≤ u)
    (hc : (2 : ℕ) ^ 90 ≤ c) (hDvd : c * q ∣ n + 1) (hn : n ≤ 10 ^ 45) :
    q ∈ coreWith2179742219647188991 b := by
  by_contra! hOut
  have hBig := hFloor q (Finset.mem_sdiff.mpr ⟨qP, hOut⟩)
  have hNum : (2 : ℕ) ^ 90 * 25364273089539473407 ≤ 10 ^ 45 + 1 :=
    (Nat.mul_le_mul hc hBig).trans ((Nat.le_of_dvd (Nat.succ_pos n) hDvd).trans (Nat.succ_le_succ hn))
  exact (by decide +kernel : ¬ (2 : ℕ) ^ 90 * 25364273089539473407 ≤ 10 ^ 45 + 1) hNum

/-- Both successors use at most one free core factor when the lower prime has high binary weight. -/
theorem small_exterior_heavy_link_shapes {n b r x : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let S := (P \ C).filter (fun p => p ≤ 10 ^ 45)
    x ∈ S → r ∈ S → r ∣ x + 1 → 4 ∣ x - 1 → 90 ≤ padicValNat 2 (r + 1) →
      ∃ a k f j g : ℕ, 90 ≤ a ∧ a < 150 ∧ k < 18 ∧ f ∈ smallLinkCoreFactors b ∧
        j < 17 ∧ g ∈ smallLinkCoreFactors b ∧
        r + 1 = 2 ^ a * 11 ^ k * f ∧ x + 1 = 2 * 11 ^ j * r * g ∧
        r ≤ 10 ^ 45 ∧ x < 10 ^ 45 := by
  intro P C S hx hr hLink hxFour hWeight
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hFloor (q : ℕ) (hq : q ∈ P \ C) : 25364273089539473407 ≤ q :=
    (floor_and_cases_of_balance hP E hm4 he4 hb hCP q (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hq).2).1
  obtain ⟨hxT, hxCap⟩ := Finset.mem_filter.mp hx
  obtain ⟨hrT, hrCap⟩ := Finset.mem_filter.mp hr
  obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hxT
  obtain ⟨hrP, hrC⟩ := Finset.mem_sdiff.mp hrT
  obtain ⟨hxPrime, hxTwo⟩ := hP x hxP
  obtain ⟨hrPrime, hrTwo⟩ := hP r hrP
  have hrPow : (2 : ℕ) ^ 90 ∣ r + 1 := (pow_dvd_pow 2 hWeight).trans pow_padicValNat_dvd
  have hrLower : (2 : ℕ) ^ 90 ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) hrPow
  have hDoubleR : (2 : ℕ) ^ 90 ≤ 2 * r := by omega
  have hTwoCop {q : ℕ} (hq : q.Prime) (hqTwo : q ≠ 2) : Nat.Coprime 2 q :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
      hqTwo ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd).symm
  have hSuccessorP {p q : ℕ} (hp : p ∈ P) (hq : q.Prime)
      (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hDiv : q ∣ p + 1) : q ∈ P :=
    (facts hP (supported_eleven (e := n.factorization 11)) E).1 q hq hq2
      (by simpa only [Finset.mem_singleton] using hq11) p hp hDiv
  have hrFactors (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hDvd : q ∣ r + 1) : q ∈ C := by
    exact factors_in_core_of_scaled_dvd (hSuccessorP hrP hq hq2 hq11 hDvd) hFloor (le_refl _)
      (((hTwoCop hq hq2).pow_left 90).mul_dvd_of_dvd_of_dvd hrPow hDvd) hrCap
  obtain ⟨hFree, hNo11, hCover⟩ := free_data b hb
  obtain ⟨a, k, _, F, hF, hrShape⟩ :=
    successor_shape_for_core hP E hm4 he4 hCP hFree hNo11 hCover hrP hrC hrFactors
  have hOddF : Nat.Coprime 2 (∏ q ∈ F, q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hqPrime, hqTwo⟩ := hP q (hCP (hFree (hF hq)))
    exact hTwoCop hqPrime hqTwo
  have hCoprime := ((by decide : Nat.Coprime 2 11).pow_right k).mul_right hOddF
  have haDvd : (2 : ℕ) ^ 90 ∣ 2 ^ a :=
    (hCoprime.pow_left 90).dvd_mul_right.mp (by simpa only [hrShape, Nat.mul_assoc] using hrPow)
  have haLo := (Nat.prime_two.pow_dvd_iff_le_factorization
    (show (2 : ℕ) ^ a ≠ 0 by positivity)).mp haDvd
  rw [Nat.factorization_pow_self Nat.prime_two] at haLo
  have hRMult : (2 : ℕ) ^ 90 ≤ 2 ^ a * 11 ^ k :=
    (Nat.pow_le_pow_right (by decide) haLo).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  obtain ⟨f, hf, hFProd, hfPos⟩ := one_free_factor_of_small_product hb hF hRMult
    (hrShape ▸ Nat.succ_le_succ hrCap)
  rw [hFProd] at hrShape
  have hrMultLe : (2 : ℕ) ^ a * 11 ^ k ≤ r + 1 := by
    rw [hrShape]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have haHi : a < 150 := by
    by_contra! hLarge
    exact (by decide +kernel : ¬ (2 : ℕ) ^ 150 ≤ 10 ^ 45 + 1)
      ((Nat.pow_le_pow_right (by decide) hLarge).trans
        ((Nat.le_mul_of_pos_right ((2 : ℕ) ^ a) (Nat.pow_pos (by decide))).trans
          (hrMultLe.trans (Nat.succ_le_succ hrCap))))
  have hkHi : k < 18 := by
    by_contra! hLarge
    exact (by decide +kernel : ¬ (2 : ℕ) ^ 90 * 11 ^ 18 ≤ 10 ^ 45 + 1)
      ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) haLo) (Nat.pow_le_pow_right (by decide) hLarge)).trans
        (hrMultLe.trans (Nat.succ_le_succ hrCap)))
  have hxOdd := Nat.odd_iff.mp (hxPrime.odd_of_ne_two hxTwo)
  have hxHi : x < 10 ^ 45 := by
    have hEven : ((10 : ℕ) ^ 45) % 2 = 0 := by decide +kernel
    omega
  have hxEven : 2 ∣ x + 1 := by omega
  let U := ({r} : Finset ℕ)
  have hrFlo : 58922351164924629223 ≤ r := by omega
  have hU : U ⊆ P \ C := Finset.singleton_subset_iff.mpr hrT
  have hxNe : x ≠ r := by
    intro hxEq
    rw [hxEq] at hLink
    have hOne : r ∣ 1 := by simpa using Nat.dvd_sub hLink (dvd_refl r)
    exact hrPrime.ne_one (Nat.dvd_one.mp hOne)
  have hxOutside : x ∈ P \ (C ∪ U) := Finset.mem_sdiff.mpr
    ⟨hxP, fun hxMem => (Finset.mem_union.mp hxMem).elim hxC
      (fun hxU => hxNe (Finset.mem_singleton.mp hxU))⟩
  have hxFactors (q : ℕ) (hq : q.Prime) (hqTwo : q ≠ 2) (hq11 : q ≠ 11)
      (hqDvd : q ∣ x + 1) : q ∈ C ∪ U := by
    by_cases hqR : q = r
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hqR)
    · have hPairDvd := ((Nat.coprime_primes hrPrime hq).mpr (Ne.symm hqR)).mul_dvd_of_dvd_of_dvd hLink hqDvd
      have hScaleDvd : 2 * r * q ∣ x + 1 := by
        rw [Nat.mul_assoc]
        exact ((hTwoCop hrPrime hrTwo).mul_right (hTwoCop hq hqTwo)).mul_dvd_of_dvd_of_dvd hxEven hPairDvd
      exact Finset.mem_union_left _ (factors_in_core_of_scaled_dvd
        (hSuccessorP hxP hq hqTwo hq11 hqDvd) hFloor hDoubleR hScaleDvd hxCap)
  have hXShape := far_small_binary_successor_shape_of_factors hP E hm4 he4 hb hCP hU
    (fun d hd => (Finset.mem_singleton.mp hd : d = r).symm ▸ hrFlo)
    hxOutside hxFactors (Nat.succ_le_of_lt hxHi) hxFour
  rcases hXShape with hOnly | hOne | hTwo
  · obtain ⟨j, H, _, hH, _, hxEq⟩ := hOnly
    have hRCore : Nat.Coprime r (∏ q ∈ H, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      have hqC := hFree (hH hq)
      exact (Nat.coprime_primes hrPrime (hP q (hCP hqC)).1).mpr
        (fun heq => hrC (heq.symm ▸ hqC))
    have hREleven : Nat.Coprime r 11 :=
      (Nat.coprime_primes hrPrime (by decide)).mpr (by omega)
    have hDisjoint := ((hTwoCop hrPrime hrTwo).symm.mul_right (hREleven.pow_right j)).mul_right hRCore
    exact ((hrPrime.coprime_iff_not_dvd.mp hDisjoint) (hxEq ▸ hLink)).elim
  · obtain ⟨d, hd, j, H, _, hH, _, hxEq⟩ := hOne
    have hdEq : d = r := Finset.mem_singleton.mp hd
    subst d
    have hXMult : (2 : ℕ) ^ 90 ≤ 2 * 11 ^ j * r :=
      hDoubleR.trans (Nat.mul_le_mul_right r (Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by decide))))
    obtain ⟨g, hg, hProd, hgPos⟩ := one_free_factor_of_small_product hb hH hXMult
      (hxEq ▸ Nat.succ_le_succ hxCap)
    rw [hProd] at hxEq
    have hxMultLe : 2 * 11 ^ j * r ≤ x + 1 := by
      rw [hxEq]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hjHi : j < 17 := by
      by_contra! hLarge
      have hrPos : (2 : ℕ) ^ 90 - 1 ≤ r := by omega
      have hProdLe : 2 * 11 ^ 17 * (2 ^ 90 - 1) ≤ 2 * 11 ^ j * r :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hLarge)) hrPos
      exact (by decide +kernel : ¬ (2 : ℕ) * 11 ^ 17 * (2 ^ 90 - 1) ≤ 10 ^ 45 + 1)
        (hProdLe.trans (hxMultLe.trans (Nat.succ_le_succ hxCap)))
    exact ⟨a, k, f, j, g, haLo, haHi, hkHi, hf, hjHi, hg, hrShape, hxEq, hrCap, hxHi⟩
  · obtain ⟨d, hd, f', hf', hNe, _, _, _⟩ := hTwo
    exact (hNe ((Finset.mem_singleton.mp hd).trans (Finset.mem_singleton.mp hf').symm)).elim

#print axioms small_exterior_heavy_link_shapes

end OMA.Erdos1052Z11SmallExteriorHeavyLinkShapes
