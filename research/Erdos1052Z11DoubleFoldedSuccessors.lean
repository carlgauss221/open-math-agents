import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11LargeTailAbundanceGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DoubleFoldedSuccessors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private weight_product_ratio from Erdos1052Z11LargeTailAbundanceGap
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 13000
set_option maxHeartbeats 7000000

private theorem successor_product_den_eq {C : Finset ℕ} (hC : ∀ p ∈ C, 0 < p) :
    (∏ p ∈ C, (p + 1)) * (∏ p ∈ C, W p).den =
      (∏ p ∈ C, W p).num.toNat * ∏ p ∈ C, p := by
  let R := ∏ p ∈ C, W p
  have hRatio := weight_product_ratio hC
  have hNonneg : 0 ≤ R := by
    dsimp only [R]
    rw [hRatio]
    positivity
  have hNum : 0 ≤ R.num := Rat.num_nonneg.mpr hNonneg
  have hCast : (R.num.toNat : ℚ) = (R.num : ℚ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℚ)) (Int.toNat_of_nonneg hNum)
  have hReduced : R = (R.num.toNat : ℚ) / R.den := by
    rw [hCast]
    exact (Rat.num_div_den R).symm
  have hProduct : 0 < ∏ p ∈ C, p := Finset.prod_pos hC
  have hProductQ : ((∏ p ∈ C, p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hProduct.ne'
  have hDenQ : (R.den : ℚ) ≠ 0 := by exact_mod_cast R.den_pos.ne'
  exact_mod_cast (div_eq_div_iff hProductQ hDenQ).mp (hRatio.symm.trans hReduced)

/-- Cancelling the normalized seeds and the large primes outside both seeds
leaves an integer multiple of the selected large successors. -/
theorem core45_large_successor_product_dvd_of_double_fold {n b : ℕ} {L : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Q := T.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let F := T.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    L ⊆ G → (∏ r ∈ N, r) ∣ (∏ p ∈ G \ L, (p + 1)) →
    (∏ p ∈ L, (p + 1)) ∣
      2 * 2 ^ m * 11 ^ e * (∏ p ∈ C, W p).den * (∏ p ∈ S \ (Q ∪ F), p) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let A := (2 : ℕ) ^ m
  let E := (11 : ℕ) ^ e
  let X := (A + 1) / 5
  let Y := (1 + E) / 122
  let Q := T.filter (fun p => p ∣ X)
  let F := T.filter (fun p => p ∣ Y)
  let N := G.filter (fun p => (¬ p ∣ A + 1) ∧ (¬ p ∣ 1 + E))
  let T₀ := T \ (Q ∪ F)
  let S₀ := S \ (Q ∪ F)
  change L ⊆ G → (∏ r ∈ N, r) ∣ (∏ p ∈ G \ L, (p + 1)) →
    (∏ p ∈ L, (p + 1)) ∣ 2 * A * E * (∏ p ∈ C, W p).den * (∏ p ∈ S₀, p)
  intro hLG hOff
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hNT : N ⊆ T := (Finset.filter_subset _ _).trans hGT
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (hTP hp)).1
  have hQT : Q ⊆ T := Finset.filter_subset _ _
  have hFT : F ⊆ T := Finset.filter_subset _ _
  have hSeedSub : Q ∪ F ⊆ T := Finset.union_subset hQT hFT
  have hSeeds : X * Y ∣ ∏ p ∈ T, p ∧ X.Coprime Y :=
    core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  have hXProd : (∏ p ∈ Q, p) = X :=
    prime_divisor_filter_product_eq hPrime ((dvd_mul_right X Y).trans hSeeds.1)
  have hYProd : (∏ p ∈ F, p) = Y :=
    prime_divisor_filter_product_eq hPrime ((dvd_mul_left Y X).trans hSeeds.1)
  have hDisj : Disjoint Q F := Finset.disjoint_left.mpr fun p hpQ hpF =>
    ((hPrime p (hQT hpQ)).coprime_iff_not_dvd.mp
      (hSeeds.2.coprime_dvd_left (Finset.mem_filter.mp hpQ).2)) (Finset.mem_filter.mp hpF).2
  have hXScale : 5 * X = A + 1 := Nat.mul_div_cancel' (five_dvd_binary_seed hm4)
  have h122 : 122 ∣ 1 + E := by
    change 122 ∣ 1 + 11 ^ e
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYScale : 122 * Y = 1 + E := Nat.mul_div_cancel' h122
  have hDivScale {p k z : ℕ} (hp : p.Prime) (hk : 0 < k) (hpk : k < p)
      (hDvd : p ∣ k * z) : p ∣ z :=
    (hp.dvd_mul.mp hDvd).resolve_left fun hD => hpk.not_ge (Nat.le_of_dvd hk hD)
  have hNSet : N = G \ (Q ∪ F) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpG, hpB, hpE⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_sdiff.mpr ⟨hpG, ?_⟩
      intro hpUnion
      rcases Finset.mem_union.mp hpUnion with hpQ | hpF
      · exact hpB (hXScale ▸ (Finset.mem_filter.mp hpQ).2.mul_left 5)
      · exact hpE (hYScale ▸ (Finset.mem_filter.mp hpF).2.mul_left 122)
    · intro hp
      obtain ⟨hpG, hpOut⟩ := Finset.mem_sdiff.mp hp
      have hpT := hGT hpG
      have hpPrime := hPrime p hpT
      have hpBig := (Finset.mem_filter.mp hpG).2
      refine Finset.mem_filter.mpr ⟨hpG, ?_, ?_⟩
      · intro hpRaw
        have hpX := hDivScale hpPrime (by decide : 0 < 5)
          ((by decide : 5 ≤ (10 : ℕ) ^ 45).trans_lt hpBig) (hXScale.symm ▸ hpRaw)
        exact hpOut (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hpT, hpX⟩)))
      · intro hpRaw
        have hpY := hDivScale hpPrime (by decide : 0 < 122)
          ((by decide : 122 ≤ (10 : ℕ) ^ 45).trans_lt hpBig) (hYScale.symm ▸ hpRaw)
        exact hpOut (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hpT, hpY⟩)))
  have hGSet : T \ S = G := by
    ext p
    simp only [S, G, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨hpT, hpNotS⟩
      exact ⟨hpT, lt_of_not_ge (fun hpSmall => hpNotS ⟨hpT, hpSmall⟩)⟩
    · rintro ⟨hpT, hpBig⟩
      exact ⟨hpT, fun hpS => hpBig.not_ge hpS.2⟩
  have hS₀T₀ : S₀ ⊆ T₀ := by
    intro p hp
    obtain ⟨hpS, hpOff⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨hST hpS, hpOff⟩
  have hT₀Set : T₀ \ S₀ = N := by
    rw [hNSet, ← hGSet]
    ext p
    simp only [T₀, S₀, Finset.mem_sdiff]
    tauto
  let coreProduct := ∏ p ∈ C, p
  let coreSuccessors := ∏ p ∈ C, (p + 1)
  let coreWeight := ∏ p ∈ C, W p
  let smallProduct := ∏ p ∈ S₀, p
  let smallSuccessors := ∏ p ∈ S, (p + 1)
  let nonseedProduct := ∏ p ∈ N, p
  let chosenSuccessors := ∏ p ∈ L, (p + 1)
  let otherSuccessors := ∏ p ∈ G \ L, (p + 1)
  have hT₀Prod : (∏ p ∈ T₀, p) = nonseedProduct * smallProduct := by
    calc
      _ = (∏ p ∈ T₀ \ S₀, p) * smallProduct := (Finset.prod_sdiff hS₀T₀).symm
      _ = _ := by rw [hT₀Set]
  have hPProd : (∏ p ∈ P, p) = (X * Y) * coreProduct * smallProduct * nonseedProduct := by
    calc
      _ = (∏ p ∈ T, p) * coreProduct := (Finset.prod_sdiff hCP).symm
      _ = ((∏ p ∈ T₀, p) * ∏ p ∈ Q ∪ F, p) * coreProduct := by
        rw [Finset.prod_sdiff hSeedSub]
      _ = _ := by rw [hT₀Prod, Finset.prod_union hDisj, hXProd, hYProd]; ac_rfl
  have hPSucc : (∏ p ∈ P, (p + 1)) =
      coreSuccessors * smallSuccessors * chosenSuccessors * otherSuccessors := by
    calc
      _ = (∏ p ∈ T, (p + 1)) * coreSuccessors := (Finset.prod_sdiff hCP).symm
      _ = ((∏ p ∈ G, (p + 1)) * smallSuccessors) * coreSuccessors := by
        rw [← Finset.prod_sdiff hST, hGSet]
      _ = _ := by rw [← Finset.prod_sdiff hLG]; ac_rfl
  have hSeedProduct : (A + 1) * (1 + E) = 610 * (X * Y) := by
    rw [← hXScale, ← hYScale]
    calc
      _ = (5 * 122) * (X * Y) := by ac_rfl
      _ = _ := rfl
  have hXPos : 0 < X := hXProd ▸ Finset.prod_pos (fun p hp => (hPrime p (hQT hp)).pos)
  have hYPos : 0 < Y := hYProd ▸ Finset.prod_pos (fun p hp => (hPrime p (hFT hp)).pos)
  have hFoldedSeeds : 610 * coreSuccessors * smallSuccessors * chosenSuccessors * otherSuccessors =
      2 * A * E * coreProduct * smallProduct * nonseedProduct := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hXPos hYPos)
    calc
      _ = (A + 1) * (1 + E) * ∏ p ∈ P, (p + 1) := by rw [hSeedProduct, hPSucc]; ac_rfl
      _ = 2 ^ (m + 1) * E * ∏ p ∈ P, p := hBalance
      _ = _ := by
        rw [show (2 : ℕ) ^ (m + 1) = 2 * A by rw [pow_succ]; exact Nat.mul_comm A 2, hPProd]
        ac_rfl
  have hCorePos : 0 < coreProduct := Finset.prod_pos fun p hp => (hP p (hCP hp)).1.pos
  have hCoreRatio : coreSuccessors * coreWeight.den = coreWeight.num.toNat * coreProduct :=
    successor_product_den_eq fun p hp => (hP p (hCP hp)).1.pos
  have hDoubleFold : (2 * A * E * coreWeight.den * smallProduct) * nonseedProduct =
      610 * coreWeight.num.toNat * smallSuccessors * chosenSuccessors * otherSuccessors := by
    apply Nat.eq_of_mul_eq_mul_left hCorePos
    calc
      _ = (2 * A * E * coreProduct * smallProduct * nonseedProduct) * coreWeight.den := by ac_rfl
      _ = (610 * coreSuccessors * smallSuccessors * chosenSuccessors * otherSuccessors) * coreWeight.den := by
        rw [hFoldedSeeds]
      _ = 610 * (coreSuccessors * coreWeight.den) * smallSuccessors * chosenSuccessors * otherSuccessors := by
        ac_rfl
      _ = _ := by rw [hCoreRatio]; ac_rfl
  have hNPos : 0 < nonseedProduct := Finset.prod_pos fun p hp => (hPrime p (hNT hp)).pos
  change nonseedProduct ∣ otherSuccessors at hOff
  change chosenSuccessors ∣ 2 * A * E * coreWeight.den * smallProduct
  apply Nat.dvd_of_mul_dvd_mul_left hNPos
  refine (mul_dvd_mul hOff (dvd_refl chosenSuccessors)).trans
    ⟨610 * coreWeight.num.toNat * smallSuccessors, ?_⟩
  calc
    _ = (2 * A * E * coreWeight.den * smallProduct) * nonseedProduct := by ac_rfl
    _ = _ := hDoubleFold
    _ = _ := by ac_rfl

#print axioms core45_large_successor_product_dvd_of_double_fold

end OMA.Erdos1052Z11DoubleFoldedSuccessors
