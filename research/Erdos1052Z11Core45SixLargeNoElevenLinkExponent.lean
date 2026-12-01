import Erdos1052Z11Core45SixLargeWithoutElevenLink
import Erdos1052Z11Core45SixLargeAtTwentyBounds
import Erdos1052Z11SeedSuccessorShapeBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SixLargeNoElevenLinkExponent

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeWithoutElevenLink (core45_six_large_bound_of_no_eleven_link)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SeedSuccessorShapeBound (core45_seed_successor_shape_bound)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 1500

private theorem eleven_successor_power_of_cofactors {e y j d A M : ℕ}
    (hy : 2 ≤ y) (hdPos : 0 < d) (hProd : d * A ≤ M)
    (hSeed : 122 * (d * y) = 1 + 11 ^ e)
    (hDvd : (11 : ℕ) ^ j ∣ y + 1) (hSucc : y + 1 ≤ 2 * 11 ^ j * (10 ^ 194 * A)) :
    (11 : ℕ) ^ j ∣ 1 + 122 * d ∧ 11 ^ e ≤ 244 * 11 ^ j * 10 ^ 194 * M := by
  let K := 1 + 122 * d
  have hKPos : 0 < K := by simp [K]
  have hKSmall : K < 11 ^ e := by
    have hSize : (122 * d) * 2 ≤ 1 + 11 ^ e := by
      rw [← hSeed, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hy
    dsimp only [K]
    omega
  have hIdentity : 11 ^ e + K = (122 * d) * (y + 1) := by
    dsimp only [K]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc 122 d y, hSeed]
    omega
  have hPowDvd : (11 : ℕ) ^ j ∣ 11 ^ e + K := hIdentity.symm ▸ hDvd.mul_left (122 * d)
  have hj : j ≤ e := by
    by_contra! hJE
    have hDvdE := (pow_dvd_pow 11 hJE.le).trans hPowDvd
    have hDvdK := (Nat.dvd_add_iff_right (dvd_refl ((11 : ℕ) ^ e))).mpr hDvdE
    exact hKSmall.not_ge (Nat.le_of_dvd hKPos hDvdK)
  have hDvdK := (Nat.dvd_add_iff_right (pow_dvd_pow 11 hj)).mpr hPowDvd
  refine ⟨hDvdK, ?_⟩
  calc
    _ ≤ 11 ^ e + K := Nat.le_add_right _ _
    _ = (122 * d) * (y + 1) := hIdentity
    _ ≤ (122 * d) * (2 * 11 ^ j * (10 ^ 194 * A)) := Nat.mul_le_mul_left _ hSucc
    _ = (122 * 2) * 11 ^ j * (10 ^ 194 * (d * A)) := by ac_rfl
    _ ≤ 244 * 11 ^ j * (10 ^ 194 * M) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hProd)
    _ = _ := by ac_rfl

/-- If the unique large eleven factor has no large successor divisor, its
small seed factors are excluded from the allowed successor support. -/
theorem core45_eleven_successor_power_constraints_without_link {n b M : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let U := S.filter (fun p => p ∣ Y)
    E.card = 1 → (∀ r ∈ N, ∀ y ∈ E, ¬ r ∣ y + 1) →
      (∏ p ∈ S, p) ≤ M →
      let d := ∏ p ∈ U, p
      d ∣ Y ∧ ∃ j, (11 : ℕ) ^ j ∣ 1 + 122 * d ∧ 11 ^ e ≤ 244 * 11 ^ j * 10 ^ 194 * M := by
  intro P T S G m e Y E N U hE hNoLink hSProd
  obtain ⟨y, hSingle⟩ := Finset.card_eq_one.mp hE
  have hyE : y ∈ E := hSingle.symm ▸ Finset.mem_singleton_self y
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hyT : y ∈ T := hGT hyG
  have hyP : y ∈ P := hTP hyT
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hYDiv : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y ((2 ^ m + 1) / 5)).trans
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hUnion : U ∪ E = T.filter (fun p => p ∣ Y) := by
    ext p
    simp only [U, E, G, S, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨⟨hpT, _⟩, hpY⟩ | ⟨⟨hpT, _⟩, hpY⟩) <;> exact ⟨hpT, hpY⟩
    · rintro ⟨hpT, hpY⟩
      rcases le_or_gt p ((10 : ℕ) ^ 45) with hp | hp
      · exact Or.inl ⟨⟨hpT, hp⟩, hpY⟩
      · exact Or.inr ⟨⟨hpT, hp⟩, hpY⟩
  have hDisjoint : Disjoint U E := Finset.disjoint_left.mpr fun p hpU hpE =>
    (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hpE)).2.not_ge (Finset.mem_filter.mp (hUS hpU)).2
  have hYProd : (∏ p ∈ U, p) * y = Y := by
    have hProd := prime_divisor_filter_product_eq (fun p hp => (hP p (hTP hp)).1) hYDiv
    rw [← hUnion, Finset.prod_union hDisjoint, hSingle, Finset.prod_singleton] at hProd
    exact hProd
  change e % 4 = 2 at he4
  have h122 : 122 ∣ (1 + 11 ^ e : ℕ) := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hyRaw : y ∣ 1 + 11 ^ e := (Finset.mem_filter.mp hyE).2.trans (Nat.div_dvd_of_dvd h122)
  obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hSupport (p : ℕ) (hpT : p ∈ T) (hpDvd : p ∣ y + 1) : p ∈ S \ U := by
    have hpP := hTP hpT
    obtain ⟨hpPrime, hpTwo⟩ := hP p hpP
    have hpEleven := (Finset.mem_filter.mp hpP).2
    have hpNoE : ¬ p ∣ 1 + 11 ^ e := fun hd => hNoEleven p hpPrime hpTwo hpEleven hd y hyP hpDvd
    refine Finset.mem_sdiff.mpr ⟨?_, fun hpU => hpNoE ((Finset.mem_filter.mp hpU).2.trans
      (Nat.div_dvd_of_dvd h122))⟩
    refine Finset.mem_filter.mpr ⟨hpT, ?_⟩
    by_contra! hpBig
    have hpG : p ∈ G := Finset.mem_filter.mpr ⟨hpT, hpBig⟩
    have hpNoB : ¬ p ∣ 2 ^ m + 1 := fun hd => hNoBinary p hpPrime hpTwo hpEleven hd y hyP hpDvd
    have hpN : p ∈ N := Finset.mem_filter.mpr ⟨hpG, hpNoB, hpNoE⟩
    exact hNoLink p hpN y hyE hpDvd
  have hyOut : y ∉ S \ U := fun hp =>
    (Finset.mem_filter.mp hyG).2.not_ge (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  obtain ⟨j, hj, hBound⟩ := core45_seed_successor_shape_bound h hS hm4 he4 hb hCore
    hyT (Or.inr hyRaw) (Finset.sdiff_subset.trans hST) hyOut hSupport
  have hUPos : 0 < ∏ p ∈ U, p := Finset.prod_pos fun p hp => (hP p (hTP (hST (hUS hp)))).1.pos
  have hJoint : (∏ p ∈ U, p) * (∏ p ∈ S \ U, p) ≤ M := by
    rw [Nat.mul_comm, Finset.prod_sdiff hUS]
    exact hSProd
  have hSeed : 122 * ((∏ p ∈ U, p) * y) = 1 + 11 ^ e := by
    rw [hYProd]
    exact Nat.mul_div_cancel' h122
  exact ⟨⟨y, hYProd.symm⟩, j, eleven_successor_power_of_cofactors
    (hP y hyP).1.two_le hUPos hJoint hSeed hj hBound⟩

theorem core45_eleven_power_le_of_single_large_factor_without_link {n b M : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let U := S.filter (fun p => p ∣ Y)
    E.card = 1 → (∀ r ∈ N, ∀ y ∈ E, ¬ r ∣ y + 1) →
      (∏ p ∈ S, p) ≤ M → (11 : ℕ) ^ e ≤ 244 * 123 * 10 ^ 194 * M * 10 ^ (45 * U.card) := by
  intro P T S G m e Y E N U hE hNoLink hSProd
  obtain ⟨_, j, hj, hBound⟩ := core45_eleven_successor_power_constraints_without_link
    h hS hm4 he4 hb hCore hE hNoLink hSProd
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have hUProd : (∏ p ∈ U, p) ≤ 10 ^ (45 * U.card) := calc
    _ ≤ ∏ _p ∈ U, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp (hUS hp)).2
    _ = _ := by rw [Finset.prod_const, ← pow_mul]
  have hPower : (11 : ℕ) ^ j ≤ 123 * 10 ^ (45 * U.card) := calc
    _ ≤ 1 + 122 * (∏ p ∈ U, p) := Nat.le_of_dvd (by omega) hj
    _ ≤ 1 + 122 * 10 ^ (45 * U.card) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hUProd) _
    _ ≤ _ := by
      have hUnit : 1 ≤ (10 : ℕ) ^ (45 * U.card) := Nat.pow_pos (by decide)
      omega
  calc
    _ ≤ 244 * 11 ^ j * 10 ^ 194 * M := hBound
    _ ≤ 244 * (123 * 10 ^ (45 * U.card)) * 10 ^ 194 * M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPower))
    _ = _ := by ac_rfl

theorem core45_eleven_exponent_le_974_of_single_large_factor_without_link {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let U := S.filter (fun p => p ∣ Y)
    E.card = 1 → (∀ r ∈ N, ∀ y ∈ E, ¬ r ∣ y + 1) →
      (∏ p ∈ S, p) ≤ 10 ^ 503 → U.card ≤ 7 → e ≤ 974 := by
  intro P T S G m e Y E N U hE hNoLink hSProd hUCard
  have hPower := core45_eleven_power_le_of_single_large_factor_without_link h hS hm4 he4 hb hCore
    hE hNoLink hSProd
  change (11 : ℕ) ^ e ≤ 244 * 123 * 10 ^ 194 * 10 ^ 503 * 10 ^ (45 * U.card) at hPower
  have hSmall : (10 : ℕ) ^ (45 * U.card) ≤ 10 ^ 315 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hCap := hPower.trans (Nat.mul_le_mul_left (244 * 123 * 10 ^ 194 * 10 ^ 503) hSmall)
  have hStrict : 244 * 123 * (10 : ℕ) ^ 194 * 10 ^ 503 * 10 ^ 315 < 11 ^ 977 := by decide +kernel
  change e % 4 = 2 at he4
  by_contra! he
  exact (hStrict.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 977 ≤ e))).not_ge hCap

/-- The absence of a large successor divisor in the eleven seed gives a
uniform upper bound in the six-large, two-binary and three-nonseed case. -/
theorem core45_six_large_eleven_exponent_le_974_of_no_eleven_link {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → N.card = 3 →
      (∀ r ∈ N, ∀ y ∈ E, ¬ r ∣ y + 1) → e ≤ 974 := by
  intro P T G m e B E N hCount hG hB hN hNoLink
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  obtain ⟨hPart, hBE, hBN, hEN⟩ :=
    large_seed_support_partition (fun p hp => (hP p (hGP hp)).1) hBig hm4 he4
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  change G = (B ∪ E) ∪ N at hPart
  have hBEN : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  have hCard : G.card = B.card + E.card + N.card := by
    rw [← Finset.card_union_of_disjoint hBE, ← Finset.card_union_of_disjoint hBEN, ← hPart]
  have hE : E.card = 1 := by omega
  have hProd := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  have hU := (core45_six_large_bound_of_no_eleven_link h hS hm4 he4 hb hCore hCount hG hB hN hNoLink).2
  exact core45_eleven_exponent_le_974_of_single_large_factor_without_link
    h hS hm4 he4 hb hCore hE hNoLink hProd hU

#print axioms core45_eleven_successor_power_constraints_without_link
#print axioms core45_eleven_power_le_of_single_large_factor_without_link
#print axioms core45_eleven_exponent_le_974_of_single_large_factor_without_link
#print axioms core45_six_large_eleven_exponent_le_974_of_no_eleven_link

end OMA.Erdos1052Z11Core45SixLargeNoElevenLinkExponent
