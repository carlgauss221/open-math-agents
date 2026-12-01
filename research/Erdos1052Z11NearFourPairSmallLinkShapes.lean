import Erdos1052Z11NearSixLargeShortSeedPacking
import Erdos1052Z11SeedSuccessorSaturation
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourPairSmallLinkShapes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearMinimumAfterCore45 (near_minimum_cases)
open OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes (near_first_candidate_floor)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11SeedSuccessorSaturation (seed_tail_successor_unique_of_saturation)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private free free_data from Erdos1052Z11Core45FarSieveData
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

private theorem successor_shape_of_exterior_cover {m e b z : ℕ} {P U : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hC : coreWith2179742219647188991 b ⊆ P) (hUP : U ⊆ P) (hP11 : 11 ∉ P)
    (hz : z ∈ P \ (coreWith2179742219647188991 b ∪ U))
    (hFactors : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ z + 1 →
      p ∈ coreWith2179742219647188991 b ∪ U) :
    ∃ a j : ℕ, ∃ F ⊆ free b ∪ U, z + 1 = 2 ^ a * 11 ^ j * ∏ p ∈ F, p := by
  let C := coreWith2179742219647188991 b
  obtain ⟨hFree, _, hCover⟩ := free_data b hb
  have hAvailable : free b ∪ U ⊆ C ∪ U := Finset.union_subset_union hFree (Finset.Subset.refl _)
  have hCore : C ∪ U ⊆ P := Finset.union_subset hC hUP
  have hCover' (p : ℕ) (hp : p ∈ C ∪ U) :
      p = 5 ∨ p = 61 ∨ p ∈ free b ∪ U ∨ ∃ q ∈ C ∪ U, p ∣ q + 1 := by
    rcases Finset.mem_union.mp hp with hpC | hpU
    · rcases hCover p hpC with hFive | hSixty | hAvail | ⟨q, hq, hDvd⟩
      · exact Or.inl hFive
      · exact Or.inr (Or.inl hSixty)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hAvail)))
      · exact Or.inr (Or.inr (Or.inr ⟨q, Finset.mem_union_left _ hq, hDvd⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hpU)))
  obtain ⟨hzP, hzC⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨a, j, _, F, hF, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hCore hAvailable
      (fun h => hP11 (hCore (hAvailable h))) hCover' hzP hzC hFactors
  exact ⟨a, j, F, hF, hEq⟩

private theorem exponent_eq_binary_weight_of_shape {z a j : ℕ} {F P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hFP : F ⊆ P)
    (hEq : z + 1 = 2 ^ a * 11 ^ j * ∏ p ∈ F, p) :
    padicValNat 2 (z + 1) = a := by
  let M := ∏ p ∈ F, p
  have hMPos : 0 < M := Finset.prod_pos fun p hp => (hP p (hFP hp)).1.pos
  have hCop : Nat.Coprime 2 M := Nat.coprime_prod_right_iff.mpr fun p hp =>
    (Nat.coprime_primes Nat.prime_two (hP p (hFP hp)).1).mpr (Ne.symm (hP p (hFP hp)).2)
  have hOdd : Nat.Coprime 2 (11 ^ j * M) := ((by decide : Nat.Coprime 2 11).pow_right j).mul_right hCop
  rw [← Nat.factorization_def _ Nat.prime_two, hEq, mul_assoc]
  change ((2 : ℕ) ^ a * (11 ^ j * M)).factorization 2 = a
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hOdd), add_zero]

/-- Given the two successor supports for a small seed link, expose their
factorizations and the binary weight of the smaller prime. -/
theorem core45_small_seed_link_shapes_of_factors {n b c r x : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    let R := S \ U
    U ⊆ S → c ∈ U → (∀ p ∈ U, p < 1191 * 10 ^ 27) →
    (∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) →
    K ⊆ R → r ∈ R \ K → x ∈ K → r ∣ x + 1 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ r + 1 → p ∈ C ∪ U) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ x + 1 → p ∈ C ∪ insert r U) →
    ∃ a k j : ℕ, ∃ F H : Finset ℕ, padicValNat 2 (r + 1) = a ∧
      r + 1 = 2 ^ a * 11 ^ k * (∏ p ∈ F, p) ∧
      x + 1 = 2 * 11 ^ j * r * (∏ p ∈ H, p) ∧
      (∀ p ∈ F, p ∈ free b ∨ p ∈ closePrimes ∨ (p ∈ nearNinePrimeList ∧ p < 1191 * 10 ^ 27)) ∧
      (∀ p ∈ H, p ∈ free b ∨ p ∈ closePrimes ∨ (p ∈ nearNinePrimeList ∧ p < 1191 * 10 ^ 27)) ∧
      58922351164924629223 ≤ r ∧ r + 1 ≤ (10 ^ 45 + 1) / 2 + 1 ∧ x + 1 ≤ 10 ^ 45 + 1 := by
  intro P C T S m e K R hUS hcU hUHi hUCat hKR hr hx hrDvd
    hrFactors hxFactors
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hSP : S ⊆ P := hST.trans Finset.sdiff_subset
  have hUP : U ⊆ P := hUS.trans hSP
  have hRS : R ⊆ S := Finset.sdiff_subset
  have hP11 : 11 ∉ P := by simp [P]
  obtain ⟨hrR, hrK⟩ := Finset.mem_sdiff.mp hr
  have hxR := hKR hx
  have hrS := hRS hrR
  have hxS := hRS hxR
  have hrP := hSP hrS
  have hxP := hSP hxS
  obtain ⟨hrPrime, hrTwo⟩ := hP r hrP
  obtain ⟨hxPrime, hxTwo⟩ := hP x hxP
  have hxCap : x + 1 ≤ 10 ^ 45 + 1 := Nat.succ_le_succ (Finset.mem_filter.mp hxS).2
  have hrBound := (two_mul_le hrPrime hrTwo hxPrime hxTwo hrDvd).trans hxCap
  have hrCap : r + 1 ≤ (10 ^ 45 + 1) / 2 + 1 :=
    Nat.succ_le_succ ((Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).mpr
      (by simpa only [Nat.mul_comm r 2] using hrBound))
  have hrC : r ∉ C := (Finset.mem_sdiff.mp (hST hrS)).2
  have hrU : r ∉ U := (Finset.mem_sdiff.mp hrR).2
  have hrD : r ∈ P \ insert c C := Finset.mem_sdiff.mpr ⟨hrP, fun h =>
    (Finset.mem_insert.mp h).elim (fun hEq => hrU (hEq.symm ▸ hcU)) hrC⟩
  obtain ⟨p, _, _, hpMem, hpMin⟩ := near_minimum_cases h hS hm4 he4 hb hCore hc hcD
  have hrLo := (near_first_candidate_floor hb hc hpMem).trans (hpMin r hrD)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have h5 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hRaw {p : ℕ} (hp : p ∈ K) : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e :=
    (Finset.mem_filter.mp hp).2.imp
      (fun h => h.trans (Nat.div_dvd_of_dvd h5)) (fun h => h.trans (Nat.div_dvd_of_dvd h122))
  have hrOut : r ∈ P \ (C ∪ U) := Finset.mem_sdiff.mpr ⟨hrP, fun h =>
    (Finset.mem_union.mp h).elim hrC hrU⟩
  have hxOut : x ∈ P \ (C ∪ insert r U) := Finset.mem_sdiff.mpr ⟨hxP, fun h => by
    rcases Finset.mem_union.mp h with hC | hU
    · exact (Finset.mem_sdiff.mp (hST hxS)).2 hC
    · exact (Finset.mem_insert.mp hU).elim (fun hEq => hrK (hEq ▸ hx)) (Finset.mem_sdiff.mp hxR).2⟩
  obtain ⟨a, k, F, hF, hrEq⟩ :=
    successor_shape_of_exterior_cover hP E hm4 he4 hb hCP hUP hP11 hrOut hrFactors
  let U' := insert r U
  have hU'P : U' ⊆ P := Finset.insert_subset hrP hUP
  obtain ⟨v, j, J, hJ, hxEq⟩ :=
    successor_shape_of_exterior_cover hP E hm4 he4 hb hCP hU'P hP11 hxOut hxFactors
  have hFreeP : free b ⊆ P := (free_data b hb).1.trans hCP
  have hFP := hF.trans (Finset.union_subset hFreeP hUP)
  have hJP := hJ.trans (Finset.union_subset hFreeP hU'P)
  have haWeight := exponent_eq_binary_weight_of_shape hP hFP hrEq
  have hvWeight := exponent_eq_binary_weight_of_shape hP hJP hxEq
  have hv : v = 1 := hvWeight.symm.trans (by
    rcases hRaw hx with hB | hE
    · exact binary_weight_of_even_seed hxPrime hxTwo (by omega : m % 2 = 0) hB
    · rw [Nat.add_comm 1] at hE
      exact binary_weight_of_even_seed hxPrime hxTwo (by omega : e % 2 = 0) hE)
  have hrJ : r ∈ J := by
    by_contra hrNot
    have hProd : r.Coprime (∏ p ∈ J, p) := Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.coprime_primes hrPrime (hP p (hJP hp)).1).mpr (fun hEq => hrNot (hEq.symm ▸ hp))
    have hEleven := (Nat.coprime_primes hrPrime (by decide : (11 : ℕ).Prime)).mpr
      (fun hEq => hP11 (hEq ▸ hrP))
    have hTwo := (Nat.coprime_primes hrPrime Nat.prime_two).mpr hrTwo
    have hCop := ((hTwo.pow_right v).mul_right (hEleven.pow_right j)).mul_right hProd
    exact (hrPrime.coprime_iff_not_dvd.mp hCop) (hxEq ▸ hrDvd)
  let H := J.erase r
  have hxProduct : x + 1 = 2 * 11 ^ j * r * ∏ p ∈ H, p := by
    rw [hxEq, hv, pow_one, ← Finset.mul_prod_erase J (fun p => p) hrJ, mul_assoc (2 * 11 ^ j)]
  have hH : H ⊆ free b ∪ U := by
    intro p hp
    obtain ⟨hpNe, hpJ⟩ := Finset.mem_erase.mp hp
    rcases Finset.mem_union.mp (hJ hpJ) with hpFree | hpU'
    · exact Finset.mem_union_left _ hpFree
    · exact Finset.mem_union_right _ ((Finset.mem_insert.mp hpU').resolve_left hpNe)
  have hAllowed (p : ℕ) (hp : p ∈ free b ∪ U) :
      p ∈ free b ∨ p ∈ closePrimes ∨ (p ∈ nearNinePrimeList ∧ p < 1191 * 10 ^ 27) := by
    rcases Finset.mem_union.mp hp with hFree | hPrev
    · exact Or.inl hFree
    · exact Or.inr ((hUCat p hPrev).imp_right (fun hNine => ⟨hNine, hUHi p hPrev⟩))
  exact ⟨a, k, j, F, H, haWeight, hrEq, hxProduct, fun p hp => hAllowed p (hF hp),
    fun p hp => hAllowed p (hH hp), hrLo, hrCap, hxCap⟩

/-- Saturation determines both successor supports and the exact binary
valuation of the smaller successor. -/
theorem core45_saturated_small_seed_link_shapes_and_weight {n b c r x : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    let R := S \ U
    U ⊆ S → c ∈ U → (∀ p ∈ U, p < 1191 * 10 ^ 27) →
    (∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) →
    K ⊆ R → R.card = 2 * K.card →
    (∀ p ∈ K, ∃ d ∈ R, d ∣ p + 1) →
    (∀ d ∈ R \ K, ∃ p ∈ K, d ∣ p + 1) →
    r ∈ R \ K → x ∈ K → r ∣ x + 1 →
    ∃ a k j : ℕ, ∃ F H : Finset ℕ, padicValNat 2 (r + 1) = a ∧
      r + 1 = 2 ^ a * 11 ^ k * (∏ p ∈ F, p) ∧
      x + 1 = 2 * 11 ^ j * r * (∏ p ∈ H, p) ∧
      (∀ p ∈ F, p ∈ free b ∨ p ∈ closePrimes ∨ (p ∈ nearNinePrimeList ∧ p < 1191 * 10 ^ 27)) ∧
      (∀ p ∈ H, p ∈ free b ∨ p ∈ closePrimes ∨ (p ∈ nearNinePrimeList ∧ p < 1191 * 10 ^ 27)) ∧
      58922351164924629223 ≤ r ∧ r + 1 ≤ (10 ^ 45 + 1) / 2 + 1 ∧ x + 1 ≤ 10 ^ 45 + 1 := by
  intro P C T S m e K R hUS hcU hUHi hUCat hKR hRCard hSupply hCoverage hr hx hrDvd
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hSP : S ⊆ P := hST.trans Finset.sdiff_subset
  have hRS : R ⊆ S := Finset.sdiff_subset
  have hRP : R ⊆ P := hRS.trans hSP
  have hP11 : 11 ∉ P := by simp [P]
  have hR11 : 11 ∉ R := fun hp => hP11 (hRP hp)
  obtain ⟨hrR, hrK⟩ := Finset.mem_sdiff.mp hr
  have hxR := hKR hx
  have hrS := hRS hrR
  have hxS := hRS hxR
  have hrP := hSP hrS
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have h5 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hRaw {p : ℕ} (hp : p ∈ K) : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e :=
    (Finset.mem_filter.mp hp).2.imp
      (fun h => h.trans (Nat.div_dvd_of_dvd h5)) (fun h => h.trans (Nat.div_dvd_of_dvd h122))
  obtain ⟨hTransfer, _, hUniqueSource, hNoBinary, _, _, _, hNoEleven⟩ :=
    facts hP (supported_eleven (e := e)) E
  have hOutside {z p : ℕ} (hz : z ∈ S) (hp : p.Prime)
      (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hDiv : p ∣ z + 1) (hpOut : p ∉ C ∪ U) :
      p ∈ R \ K := by
    have hp11' : p ∉ ({11} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hp11
    have hzP := hSP hz
    have hpP := hTransfer p hp hp2 hp11' z hzP hDiv
    have hpLe : p ≤ 10 ^ 45 := by
      have hTwo := two_mul_le hp hp2 (hP z hzP).1 (hP z hzP).2 hDiv
      have hzLe : z ≤ 10 ^ 45 := (Finset.mem_filter.mp hz).2
      omega
    have hpS : p ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hpP, fun hpC => hpOut (Finset.mem_union_left _ hpC)⟩, hpLe⟩
    have hpK : p ∉ K := fun hpK =>
      (hRaw hpK).elim (fun h => hNoBinary p hp hp2 hp11' h z hzP hDiv)
        (fun h => hNoEleven p hp hp2 hp11' h z hzP hDiv)
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hpS, fun h => hpOut (Finset.mem_union_right _ h)⟩, hpK⟩
  have hrFactors (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hDiv : p ∣ r + 1) :
      p ∈ C ∪ U := by
    by_contra hpOut
    obtain ⟨z, hz, hzDvd⟩ := hCoverage p (hOutside hrS hp hp2 hp11 hDiv hpOut)
    have hrEq := hUniqueSource p hp hp2 (by simpa only [Finset.mem_singleton] using hp11)
      r hrP z (hRP (hKR hz)) hDiv hzDvd
    exact hrK (hrEq.symm ▸ hz)
  have hKFilter : K = R.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122) := by
    apply Finset.Subset.antisymm
    · intro p hp
      exact Finset.mem_filter.mpr ⟨hKR hp, (Finset.mem_filter.mp hp).2⟩
    · intro p hp
      obtain ⟨hpR, hpDvd⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hRS hpR, hpDvd⟩
  obtain ⟨d, _, hdUnique⟩ := seed_tail_successor_unique_of_saturation hP E hRP hR11 h5 h122
    (fun p hp => hSupply p (hKFilter.symm ▸ hp)) (hKFilter ▸ hRCard) x (hKFilter ▸ hx)
  have hxFactors (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hDiv : p ∣ x + 1) :
      p ∈ C ∪ insert r U := by
    by_cases hpIn : p ∈ C ∪ U
    · exact Finset.union_subset_union (Finset.Subset.refl C) (Finset.subset_insert r U) hpIn
    · have hpR := (Finset.mem_sdiff.mp (hOutside hxS hp hp2 hp11 hDiv hpIn)).1
      have hEq := (hdUnique p ⟨hpR, hDiv⟩).trans (hdUnique r ⟨hrR, hrDvd⟩).symm
      exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl hEq))
  exact core45_small_seed_link_shapes_of_factors h hS hm4 he4 hb hCore hc hcD
    hUS hcU hUHi hUCat hKR hr hx hrDvd hrFactors hxFactors

/-- A saturated small seed link has both successors supported on the
core and the prefix, with the supplier the only additional factor
in the seed divisor's successor. -/
theorem core45_saturated_small_seed_link_shapes {n b c r x : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    let R := S \ U
    U ⊆ S → c ∈ U → (∀ p ∈ U, p < 1191 * 10 ^ 27) →
    (∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) →
    K ⊆ R → R.card = 2 * K.card →
    (∀ p ∈ K, ∃ d ∈ R, d ∣ p + 1) →
    (∀ d ∈ R \ K, ∃ p ∈ K, d ∣ p + 1) →
    r ∈ R \ K → x ∈ K → r ∣ x + 1 → 50 ≤ padicValNat 2 (r + 1) →
    ∃ a k j : ℕ, ∃ F H : Finset ℕ, 50 ≤ a ∧
      r + 1 = 2 ^ a * 11 ^ k * (∏ p ∈ F, p) ∧
      x + 1 = 2 * 11 ^ j * r * (∏ p ∈ H, p) ∧
      (∀ p ∈ F, p ∈ free b ∨ p ∈ closePrimes ∨ (p ∈ nearNinePrimeList ∧ p < 1191 * 10 ^ 27)) ∧
      (∀ p ∈ H, p ∈ free b ∨ p ∈ closePrimes ∨ (p ∈ nearNinePrimeList ∧ p < 1191 * 10 ^ 27)) ∧
      58922351164924629223 ≤ r ∧ r + 1 ≤ (10 ^ 45 + 1) / 2 + 1 ∧ x + 1 ≤ 10 ^ 45 + 1 := by
  intro P C T S m e K R hUS hcU hUHi hUCat hKR hRCard hSupply hCoverage hr hx hrDvd hWeight
  obtain ⟨a, k, j, F, H, ha, hREq, hXEq, hF, hH, hrLo, hrHi, hxHi⟩ :=
    core45_saturated_small_seed_link_shapes_and_weight h hS hm4 he4 hb hCore hc hcD
      hUS hcU hUHi hUCat hKR hRCard hSupply hCoverage hr hx hrDvd
  exact ⟨a, k, j, F, H, ha ▸ hWeight, hREq, hXEq, hF, hH, hrLo, hrHi, hxHi⟩

#print axioms core45_small_seed_link_shapes_of_factors
#print axioms core45_saturated_small_seed_link_shapes_and_weight
#print axioms core45_saturated_small_seed_link_shapes

end OMA.Erdos1052Z11NearFourPairSmallLinkShapes
