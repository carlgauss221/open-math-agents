import Erdos1052Z11FarPrefixAbundanceGate361
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PrefixAbundanceGateOfBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361 (farPrefixGate361)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_le abundance_eq_of_balance)
open private W weight_one from Erdos1052Z11Without240283
open private tail_weights_le_pow weight_at_floor weight_product_ratio from Erdos1052Z11LargeTailAbundanceGap
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private prefix_products_eq seed_ratio_gt_one far_prefix_gate361_of_weights
  from Erdos1052Z11FarPrefixAbundanceGate361

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512

/-- The abundance gate at the least remaining exterior, above or below the large-prime cutoff. -/
theorem core45_prefix_gate361_of_exterior_minimum {n b x smallCap : ℕ} {xs : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    S.card + (G.card - 7) ≤ smallCap → xs.Nodup → xs.toFinset ⊆ S →
      x ∈ T \ xs.toFinset → (∀ y ∈ T \ xs.toFinset, x ≤ y) →
      farPrefixGate361 (prefixProducts b xs) (smallCap - xs.length) x := by
  intro P T S G hBudget hNodup hSub hx hMin
  let C := coreWith2179742219647188991 b
  let U := xs.toFinset
  let D := C ∪ U
  let Q := S \ U
  let R := prefixProducts b xs
  let m := padicValNat 2 n
  let e := n.factorization 11
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change C ⊆ P at hCP
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hDP : D ⊆ P := Finset.union_subset hCP (hSub.trans hSP)
  have hDisjoint : Disjoint C U := Finset.disjoint_left.mpr fun p hpC hpU =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hSub hpU)).1).2 hpC
  have hProducts : R = ((∏ p ∈ D, (p + 1)), ∏ p ∈ D, p) :=
    prefix_products_eq hb hNodup fun p hp hpC =>
      (Finset.disjoint_left.mp hDisjoint hpC) (List.mem_toFinset.mpr hp)
  have hPrefix : (∏ p ∈ D, W p) = (R.1 : ℚ) / R.2 := by
    rw [hProducts]
    exact weight_product_ratio fun p hp => (hP p (hDP hp)).1.pos
  have hDen : 0 < R.2 := by
    rw [hProducts]
    exact Finset.prod_pos fun p hp => (hP p (hDP hp)).1.pos
  have hWeightNonneg (p : ℕ) : 0 ≤ W p := zero_le_one.trans (weight_one p)
  have hProductPos (F : Finset ℕ) : 0 < ∏ p ∈ F, W p :=
    Finset.prod_pos fun p _ => zero_lt_one.trans_le (weight_one p)
  have hBalance : seedRatio m e * (∏ p ∈ P, W p) = 2 := abundance_eq_of_balance hP E

  obtain ⟨hxT, hxU⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hxP, hxC⟩ := Finset.mem_sdiff.mp hxT
  have hxPos := (hP x hxP).1.pos
  have hxD : x ∉ D := fun hp => (Finset.mem_union.mp hp).elim hxC hxU
  have hNextSub : insert x D ⊆ P := Finset.insert_subset hxP hDP
  have hRawLe : (R.1 : ℚ) / R.2 * W x ≤ ∏ p ∈ P, W p := calc
    _ = ∏ p ∈ insert x D, W p := by rw [Finset.prod_insert hxD, hPrefix, mul_comm]
    _ ≤ _ := by
      rw [← Finset.prod_sdiff (f := W) hNextSub]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (Finset.one_le_prod fun p _ => weight_one p) (hProductPos (insert x D)).le
  have hRaw : (R.1 : ℚ) / R.2 * W x < 2 := hRawLe.trans_lt (by
    simpa only [one_mul, hBalance] using mul_lt_mul_of_pos_right (seed_ratio_gt_one m e) (hProductPos P))
  refine far_prefix_gate361_of_weights hDen hxPos hRaw ?_

  have hUCard : U.card = xs.length := List.toFinset_card_of_nodup hNodup
  have hSCount : Q.card + U.card = S.card := Finset.card_sdiff_add_card_eq_card hSub
  have hTailSize : Q.card + (G.card - 7) ≤ smallCap - xs.length := by omega
  have hSmall : (∏ p ∈ Q, W p) ≤ W x ^ Q.card :=
    tail_weights_le_pow hxPos le_rfl fun p hp => by
      obtain ⟨hpS, hpU⟩ := Finset.mem_sdiff.mp hp
      exact hMin p (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hpS).1, hpU⟩)
  let floor := max x (10 ^ 45)
  have hFloorPos : 0 < floor := hxPos.trans_le (le_max_left _ _)
  have hGFloor (p : ℕ) (hp : p ∈ G) : floor ≤ p := by
    obtain ⟨hpT, hpCut⟩ := Finset.mem_filter.mp hp
    have hpNotU : p ∉ U := fun hpU => hpCut.not_ge (Finset.mem_filter.mp (hSub hpU)).2
    exact max_le_iff.mpr ⟨hMin p (Finset.mem_sdiff.mpr ⟨hpT, hpNotU⟩), hpCut.le⟩
  have hWCut : W floor ≤ W (10 ^ 45) := weight_at_floor (by decide) (le_max_right _ _)
  have hWX : W floor ≤ W x := weight_at_floor hxPos (le_max_left _ _)
  have hLarge : (∏ p ∈ G, W p) ≤ W (10 ^ 45) ^ 7 * W x ^ (G.card - 7) := calc
    _ ≤ W floor ^ G.card := tail_weights_le_pow hFloorPos le_rfl hGFloor
    _ = W floor ^ min G.card 7 * W floor ^ (G.card - 7) := by
      rw [← pow_add]
      congr 1
      omega
    _ ≤ _ := mul_le_mul
      ((pow_le_pow_left₀ (hWeightNonneg _) hWCut _).trans
        (pow_le_pow_right₀ (weight_one _) (Nat.min_le_right _ _)))
      (pow_le_pow_left₀ (hWeightNonneg _) hWX _)
      (pow_nonneg (hWeightNonneg _) _) (pow_nonneg (hWeightNonneg _) _)
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCP
  have hSeed : seedRatio m e ≤ W (10 ^ 45) :=
    (seedRatio_le hm he).trans (by decide +kernel : seedRatio 382 78 ≤ W (10 ^ 45))
  have hLargeAndSeeds : seedRatio m e * (∏ p ∈ G, W p) ≤
      W (10 ^ 45) ^ 8 * W x ^ (G.card - 7) := calc
    _ ≤ W (10 ^ 45) * (W (10 ^ 45) ^ 7 * W x ^ (G.card - 7)) :=
      mul_le_mul hSeed hLarge (hProductPos G).le (hWeightNonneg _)
    _ = _ := by rw [← mul_assoc, ← pow_succ']
  have hCoreSplit : (∏ p ∈ T, W p) * (∏ p ∈ C, W p) = ∏ p ∈ P, W p :=
    Finset.prod_sdiff hCP
  have hExteriorSplit : (∏ p ∈ S, W p) * (∏ p ∈ G, W p) = ∏ p ∈ T, W p := by
    simpa only [S, G, not_le] using
      Finset.prod_filter_mul_prod_filter_not T (fun p => p ≤ (10 : ℕ) ^ 45) W
  have hSmallSplit : (∏ p ∈ Q, W p) * (∏ p ∈ U, W p) = ∏ p ∈ S, W p :=
    Finset.prod_sdiff hSub
  have hGrouped : (seedRatio m e * (∏ p ∈ G, W p)) * (∏ p ∈ D, W p) * (∏ p ∈ Q, W p) = 2 := by
    change (seedRatio m e * (∏ p ∈ G, W p)) * (∏ p ∈ C ∪ U, W p) * (∏ p ∈ Q, W p) = 2
    rw [Finset.prod_union hDisjoint]
    calc
      _ = seedRatio m e *
          ((((∏ p ∈ Q, W p) * (∏ p ∈ U, W p)) * (∏ p ∈ G, W p)) * (∏ p ∈ C, W p)) := by ac_rfl
      _ = _ := by rw [hSmallSplit, hExteriorSplit, hCoreSplit, hBalance]
  calc
    (2 : ℚ) = (seedRatio m e * (∏ p ∈ G, W p)) * (∏ p ∈ D, W p) * (∏ p ∈ Q, W p) := hGrouped.symm
    _ ≤ (W (10 ^ 45) ^ 8 * W x ^ (G.card - 7)) * (∏ p ∈ D, W p) * W x ^ Q.card :=
      mul_le_mul (mul_le_mul_of_nonneg_right hLargeAndSeeds (hProductPos D).le) hSmall
        (hProductPos Q).le (mul_nonneg (mul_nonneg (pow_nonneg (hWeightNonneg _) _)
          (pow_nonneg (hWeightNonneg _) _)) (hProductPos D).le)
    _ = W (10 ^ 45) ^ 8 * (∏ p ∈ D, W p) * W x ^ (Q.card + (G.card - 7)) := by
      rw [pow_add]
      ring
    _ ≤ _ := by
      rw [← hPrefix]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (weight_one _) hTailSize)
        (mul_nonneg (pow_nonneg (hWeightNonneg _) _) (hProductPos D).le)

/-- Extra large exteriors can take small-prime slots in the abundance upper bound. -/
theorem core45_prefix_gate361_of_count_budget {n b x smallCap : ℕ} {xs : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    S.card + (G.card - 7) ≤ smallCap → xs.Nodup → xs.toFinset ⊆ S →
      x ∈ S \ xs.toFinset → (∀ y ∈ S \ xs.toFinset, x ≤ y) →
      farPrefixGate361 (prefixProducts b xs) (smallCap - xs.length) x := by
  intro P T S G hBudget hNodup hSub hx hMin
  obtain ⟨hxS, hxU⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hxT, hxCut⟩ := Finset.mem_filter.mp hxS
  refine core45_prefix_gate361_of_exterior_minimum h hS hm4 he4 hb hCore hBudget hNodup hSub
    (Finset.mem_sdiff.mpr ⟨hxT, hxU⟩) ?_
  intro y hy
  obtain ⟨hyT, hyU⟩ := Finset.mem_sdiff.mp hy
  by_cases hySmall : y ≤ (10 : ℕ) ^ 45
  · exact hMin y (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyT, hySmall⟩, hyU⟩)
  · exact hxCut.trans (lt_of_not_ge hySmall).le

/-- The two seed weights fit within one exterior weight at the large-prime
cutoff. This permits the same integer comparison with up to seven large
exteriors and any supplied bound for the small count. -/
theorem core45_prefix_gate361_of_bounds {n b x smallCap : ℕ} {xs : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    S.card ≤ smallCap → G.card ≤ 7 → xs.Nodup → xs.toFinset ⊆ S →
      x ∈ S \ xs.toFinset → (∀ y ∈ S \ xs.toFinset, x ≤ y) →
      farPrefixGate361 (prefixProducts b xs) (smallCap - xs.length) x := by
  intro P T S G hSCap hG hNodup hSub hx hMin
  have hBudget : S.card + (G.card - 7) ≤ smallCap := by omega
  exact core45_prefix_gate361_of_count_budget h hS hm4 he4 hb hCore hBudget hNodup hSub hx hMin

#print axioms core45_prefix_gate361_of_exterior_minimum
#print axioms core45_prefix_gate361_of_count_budget
#print axioms core45_prefix_gate361_of_bounds

end OMA.Erdos1052Z11PrefixAbundanceGateOfBounds
