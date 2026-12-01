import Erdos1052Z11FarPrefixAbundanceGate361Data
import Erdos1052Z11TenPrefixProducts
import Erdos1052Z11WeightedExteriorAfterCore45
import Erdos1052Z11NearExactTenCountGap
import Erdos1052Z11LargeTailAbundanceGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarPrefixAbundanceGate361

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts extendProducts)
open OMA.Erdos1052Z11SingleExteriorGapData (core_products_eq)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_le seedRatio_nonneg abundance_eq_of_balance)
open private W weight_one from Erdos1052Z11Without240283
open private weight_ratio from Erdos1052Z11FifthPrefixGapSieve
open private W_pow_le from Erdos1052Z11NearExactTenCountGap
open private tail_weights_le_pow weight_product_ratio from Erdos1052Z11LargeTailAbundanceGap
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512

private theorem prefix_products_eq {b : ℕ} {xs : List ℕ}
    (hb : b ∈ partners) (hNodup : xs.Nodup)
    (hOutside : ∀ p ∈ xs, p ∉ coreWith2179742219647188991 b) :
    let D := coreWith2179742219647188991 b ∪ xs.toFinset
    prefixProducts b xs = ((∏ p ∈ D, (p + 1)), ∏ p ∈ D, p) := by
  let C := coreWith2179742219647188991 b
  change prefixProducts b xs = ((∏ p ∈ C ∪ xs.toFinset, (p + 1)), ∏ p ∈ C ∪ xs.toFinset, p)
  induction xs using List.reverseRecOn with
  | nil => simpa [prefixProducts, C] using core_products_eq hb
  | append_singleton ys y ih =>
      obtain ⟨hN, _, hDis⟩ := List.nodup_append'.mp hNodup
      have hyC := hOutside y (List.mem_append_right _ (by simp))
      have hyS : y ∉ ys := fun hy => (List.disjoint_iff_ne.mp hDis y hy y (by simp)) rfl
      have hy : y ∉ C ∪ ys.toFinset := fun hp =>
        (Finset.mem_union.mp hp).elim hyC (fun h => hyS (List.mem_toFinset.mp h))
      have hStep : C ∪ (ys ++ [y]).toFinset = insert y (C ∪ ys.toFinset) := by
        ext p
        simp [List.toFinset_append, or_comm]
      have hOld := ih hN (fun p hp => hOutside p (List.mem_append_left _ hp))
      have hExt : prefixProducts b (ys ++ [y]) = extendProducts (prefixProducts b ys) y := by
        simp [prefixProducts]
      rw [hExt, hOld, hStep]
      simp only [Finset.prod_insert hy, extendProducts, Nat.mul_comm]

private theorem seed_ratio_gt_one (m e : ℕ) : 1 < seedRatio m e := by
  unfold seedRatio
  have hEleven : (1 : ℚ) ≤ 1 + 1 / 11 ^ e := le_add_of_nonneg_right (by positivity)
  calc
    _ < 1 + 1 / (2 : ℚ) ^ m := lt_add_of_pos_right 1 (by positivity)
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hEleven (by positivity :
      (0 : ℚ) ≤ 1 + 1 / 2 ^ m)

/-- Convert a strict raw prefix bound and an upper tail bound to the integer test. -/
private theorem far_prefix_gate361_of_weights {R : ℕ × ℕ} {rest x : ℕ}
    (hDen : 0 < R.2) (hx : 0 < x)
    (hRaw : (R.1 : ℚ) / R.2 * W x < 2)
    (hUpper : 2 ≤ W (10 ^ 45) ^ 8 * ((R.1 : ℚ) / R.2) * W x ^ rest) :
    farPrefixGate361 R rest x := by
  let L : ℕ := 10 ^ 45
  let α := farPrefixAlpha361 R
  let β := farPrefixBeta361 R
  have hDenQ : (0 : ℚ) < R.2 := Nat.cast_pos.mpr hDen
  have hxQ : (0 : ℚ) < x := Nat.cast_pos.mpr hx
  have hxSucc : (0 : ℚ) < (x : ℚ) + 1 := by positivity
  constructor
  · rw [weight_ratio hx, div_mul_div_comm] at hRaw
    have hCross : R.1 * (x + 1) < 2 * (R.2 * x) := by
      exact_mod_cast (div_lt_iff₀ (mul_pos hDenQ hxQ)).mp hRaw
    simpa only [mul_assoc] using hCross
  · change (α - β) * (x + 1) ≤ rest * α
    by_cases hMany : x + 1 ≤ rest
    · simpa only [Nat.mul_comm α rest] using Nat.mul_le_mul (Nat.sub_le α β) hMany
    by_cases hDeficit : β ≤ α
    · have hL : 0 < L := by decide
      have hLQ : (0 : ℚ) < L := Nat.cast_pos.mpr hL
      have hAlpha : (0 : ℚ) < α := by
        apply Nat.cast_pos.mpr
        exact Nat.mul_pos (Nat.mul_pos (by decide) hDen) (pow_pos hL 8)
      have hLoss : (rest : ℚ) / ((x : ℚ) + 1) < 1 := by
        apply (div_lt_iff₀ hxSucc).mpr
        simpa only [one_mul] using (show (rest : ℚ) < (x : ℚ) + 1 by
          exact_mod_cast (Nat.lt_of_not_ge hMany))
      let F : ℚ := W L ^ 8 * ((R.1 : ℚ) / R.2)
      have hF_nonneg : 0 ≤ F :=
        mul_nonneg (pow_nonneg (zero_le_one.trans (weight_one L)) _)
          (div_nonneg (Nat.cast_nonneg _) hDenQ.le)
      have hUpper' : (2 : ℚ) ≤ F / (1 - (rest : ℚ) / ((x : ℚ) + 1)) := by
        have h := mul_le_mul_of_nonneg_left (W_pow_le hx hLoss) hF_nonneg
        simpa only [mul_one_div] using hUpper.trans h
      have hRatio : F = 2 * ((β : ℚ) / α) := by
        change W L ^ 8 * ((R.1 : ℚ) / R.2) =
          2 * ((((R.1 * (L + 1) ^ 8 : ℕ) : ℚ)) / (((2 * R.2 * L ^ 8 : ℕ) : ℚ)))
        rw [weight_ratio hL, div_pow]
        push_cast
        field_simp [hDenQ.ne', hLQ.ne']
      have hLinear := (le_div_iff₀ (sub_pos.mpr hLoss)).mp hUpper'
      rw [hRatio] at hLinear
      have hDiff : 1 - (β : ℚ) / α ≤ (rest : ℚ) / ((x : ℚ) + 1) := by
        linarith only [hLinear]
      rw [one_sub_div hAlpha.ne'] at hDiff
      have hCross := (div_le_div_iff₀ hAlpha hxSucc).mp hDiff
      rw [← Nat.cast_sub hDeficit] at hCross
      exact_mod_cast hCross
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hDeficit)), Nat.zero_mul]
      exact Nat.zero_le _

/-- Any next small exterior of a distinct small prefix passes the two integer
abundance comparisons when there are six large exteriors. -/
theorem core45_prefix_gate361 {n b x : ℕ} {xs : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → xs.Nodup → xs.toFinset ⊆ S →
      x ∈ S \ xs.toFinset → (∀ y ∈ S \ xs.toFinset, x ≤ y) →
      farPrefixGate361 (prefixProducts b xs) (14 - xs.length) x := by
  intro P T S G hCount hG hNodup hSub hx hMin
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

  obtain ⟨hxS, hxU⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨_, hxC⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hxS).1
  have hxP := hSP hxS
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

  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hUCard : U.card = xs.length := List.toFinset_card_of_nodup hNodup
  have hSCount : Q.card + U.card = S.card := Finset.card_sdiff_add_card_eq_card hSub
  have hLen : xs.length ≤ S.card := hUCard ▸ Finset.card_le_card hSub
  have hRestLength : 14 - xs.length + xs.length = 14 := Nat.sub_add_cancel (by omega)
  have hQCard : Q.card ≤ 14 - xs.length := by omega
  have hSmall : (∏ p ∈ Q, W p) ≤ W x ^ (14 - xs.length) :=
    tail_weights_le_pow hxPos hQCard hMin
  have hLarge : (∏ p ∈ G, W p) ≤ W (10 ^ 45) ^ 6 :=
    tail_weights_le_pow (by decide) hG.le fun p hp => (Finset.mem_filter.mp hp).2.le
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCP
  have hSeed : seedRatio m e ≤ W (10 ^ 45) ^ 2 :=
    (seedRatio_le hm he).trans (by decide +kernel : seedRatio 382 78 ≤ W (10 ^ 45) ^ 2)
  have hLargeAndSeeds : seedRatio m e * (∏ p ∈ G, W p) ≤ W (10 ^ 45) ^ 8 := calc
    _ ≤ W (10 ^ 45) ^ 2 * W (10 ^ 45) ^ 6 :=
      mul_le_mul hSeed hLarge (hProductPos G).le (pow_nonneg (hWeightNonneg _) _)
    _ = _ := (pow_add _ 2 6).symm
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
    _ ≤ W (10 ^ 45) ^ 8 * (∏ p ∈ D, W p) * W x ^ (14 - xs.length) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hLargeAndSeeds (hProductPos D).le) hSmall
        (hProductPos Q).le (mul_nonneg (pow_nonneg (hWeightNonneg _) _) (hProductPos D).le)
    _ = _ := by rw [hPrefix]

/-- Any next small exterior of a distinct prefix passes the two integer
abundance comparisons when there are six large exteriors. -/
theorem core45_far_prefix_gate361 {n b x : ℕ} {xs : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → xs.Nodup → xs.length ≤ 8 → xs.toFinset ⊆ S →
      x ∈ S \ xs.toFinset → (∀ y ∈ S \ xs.toFinset, x ≤ y) →
      farPrefixGate361 (prefixProducts b xs) (14 - xs.length) x := by
  intro P T S G hCount hG hNodup _hLen hSub hx hMin
  exact core45_prefix_gate361 h hS hm4 he4 hb hCore hCount hG hNodup hSub hx hMin

#print axioms core45_prefix_gate361
#print axioms core45_far_prefix_gate361

end OMA.Erdos1052Z11FarPrefixAbundanceGate361
