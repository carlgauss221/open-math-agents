import Erdos1052H2Z41AdditionalPrimesWith5502883387

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_nonneg two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 kk_le)
open private ratio from Erdos1052H2Z41With26407Cap
open private pure_prime_large ratio_one_le ratio_le_of_le from Erdos1052H2Z41LimitSharedSource
open private even_supplier_multiplier from Erdos1052H2Z41LeafSources

private def firstThree : Finset ℕ := {1762131967, 2147483647, 2751458011}
private def smallRemainder : Finset ℕ := smallAdditionalPrimesWith5502883387 \ firstThree
private def caseCore (C : Finset ℕ) : Finset ℕ := coreWith5502883387 ∪ C
private def unassignedBase : Finset ℕ := {3361, 26407, 166783, 16777183, 2096893, 5502883387}
private def available (C : Finset ℕ) : Finset ℕ :=
  (unassignedBase ∪ C).filter (fun q => ¬ ∃ v ∈ C, q ∣ v + 1)

private def minimum (q : ℕ) : ℕ :=
  if q = 16777183 then 451104896503 else max 60000000000 (2 * q - 1)
private theorem minimum_pos (q : ℕ) : 1 < minimum q := by
  unfold minimum
  split
  · decide
  · exact (by decide : 1 < 60000000000).trans_le (le_max_left _ _)

private def source3361 : Finset ℕ := {14555644027, 14825182783, 28194111487}
private def source26407 : Finset ℕ := {4434685951, 14555644027, 55379492863}

private def compatible (C : Finset ℕ) : Prop :=
  (C ∩ source3361).card ≤ 1 ∧ (C ∩ source26407).card ≤ 1
private instance (C : Finset ℕ) : Decidable (compatible C) := by
  unfold compatible
  infer_instance

private def numerator (C : Finset ℕ) : ℕ :=
  (2 ^ 61 + 1) * (1 + 41 ^ 32) * (10 ^ 13 + 31) *
    (∏ p ∈ caseCore C, (p + 1)) * ∏ q ∈ available C, (minimum q + 1)
private def denominator (C : Finset ℕ) : ℕ :=
  (2 ^ 61) * (41 ^ 32) * (10 ^ 13) *
    (∏ p ∈ caseCore C, p) * ∏ q ∈ available C, (minimum q - 1)

private def splitHead : Finset ℕ := {4434685951, 7414796863, 11005766773}
private def splitTail : Finset ℕ := smallRemainder \ splitHead
private def initial (a : Fin 8) : Finset ℕ :=
  match a with
  | 0 => ∅
  | 1 => {4434685951}
  | 2 => {7414796863}
  | 3 => {11005766773}
  | 4 => {4434685951, 7414796863}
  | 5 => {4434685951, 11005766773}
  | 6 => {7414796863, 11005766773}
  | _ => splitHead

private theorem initial_complete :
    ∀ D ∈ splitHead.powerset, ∃ a : Fin 8, initial a = D := by decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16384 in
private theorem arithmetic_cases_0 :
    ∀ D ∈ splitTail.powerset, compatible (initial 0 ∪ D) →
      numerator (initial 0 ∪ D) < 2 * denominator (initial 0 ∪ D) := by decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16384 in
private theorem arithmetic_cases_1 :
    ∀ D ∈ splitTail.powerset, compatible (initial 1 ∪ D) →
      numerator (initial 1 ∪ D) < 2 * denominator (initial 1 ∪ D) := by decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16384 in
private theorem arithmetic_cases_2 :
    ∀ D ∈ splitTail.powerset, compatible (initial 2 ∪ D) →
      numerator (initial 2 ∪ D) < 2 * denominator (initial 2 ∪ D) := by decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16384 in
private theorem arithmetic_cases_3 :
    ∀ D ∈ splitTail.powerset, compatible (initial 3 ∪ D) →
      numerator (initial 3 ∪ D) < 2 * denominator (initial 3 ∪ D) := by decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16384 in
private theorem arithmetic_cases_4 :
    ∀ D ∈ splitTail.powerset, compatible (initial 4 ∪ D) →
      numerator (initial 4 ∪ D) < 2 * denominator (initial 4 ∪ D) := by decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16384 in
private theorem arithmetic_cases_5 :
    ∀ D ∈ splitTail.powerset, compatible (initial 5 ∪ D) →
      numerator (initial 5 ∪ D) < 2 * denominator (initial 5 ∪ D) := by decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16384 in
private theorem arithmetic_cases_6 :
    ∀ D ∈ splitTail.powerset, compatible (initial 6 ∪ D) →
      numerator (initial 6 ∪ D) < 2 * denominator (initial 6 ∪ D) := by decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16384 in
private theorem arithmetic_cases_7 :
    ∀ D ∈ splitTail.powerset, compatible (initial 7 ∪ D) →
      numerator (initial 7 ∪ D) < 2 * denominator (initial 7 ∪ D) := by decide


private theorem arithmetic_cases (a : Fin 8) :
    ∀ D ∈ splitTail.powerset, compatible (initial a ∪ D) →
      numerator (initial a ∪ D) < 2 * denominator (initial a ∪ D) := by
  fin_cases a
  · exact arithmetic_cases_0
  · exact arithmetic_cases_1
  · exact arithmetic_cases_2
  · exact arithmetic_cases_3
  · exact arithmetic_cases_4
  · exact arithmetic_cases_5
  · exact arithmetic_cases_6
  · exact arithmetic_cases_7

private theorem checked_cap {C : Finset ℕ} (hC : C ⊆ smallRemainder) (hCompat : compatible C) :
    numerator C < 2 * denominator C := by
  let A := C ∩ splitHead
  let B := C \ splitHead
  have hA : A ∈ splitHead.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have hB : B ∈ splitTail.powerset := Finset.mem_powerset.mpr fun p hp => by
    obtain ⟨hpC, hpNot⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨hC hpC, hpNot⟩
  obtain ⟨a, ha⟩ := initial_complete A hA
  have hSplit : initial a ∪ B = C := by
    rw [ha, Finset.union_comm]
    exact Finset.sdiff_union_inter C splitHead
  exact hSplit ▸ arithmetic_cases a B hB (hSplit.symm ▸ hCompat)

private def supplierProduct (C : Finset ℕ) : ℚ := ∏ q ∈ available C, ratio (minimum q)

set_option maxHeartbeats 2200000 in
private theorem numeric_cap {C : Finset ℕ} (hC : C ⊆ smallRemainder)
    (hCompat : compatible C) (hcorePos : ∀ p ∈ caseCore C, 0 < p) :
    (1 + 1 / (2 : ℚ) ^ 61) *
      (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (∏ p ∈ caseCore C, (1 + 1 / (p : ℚ))) *
      (supplierProduct C * (1 + 31 / (10 : ℚ) ^ 13)) < 2 := by
  have hcPos : 0 < ∏ p ∈ caseCore C, p := Finset.prod_pos hcorePos
  have hsPos : 0 < ∏ q ∈ available C, (minimum q - 1) :=
    Finset.prod_pos fun q _ => Nat.sub_pos_of_lt (minimum_pos q)
  have hdPos : 0 < denominator C := by
    unfold denominator
    exact Nat.mul_pos (Nat.mul_pos (by decide) hcPos) hsPos
  have hn := checked_cap hC hCompat
  have hR : (numerator C : ℚ) / denominator C < 2 :=
    (div_lt_iff₀ (by exact_mod_cast hdPos)).mpr (by exact_mod_cast hn)
  have hCP : (∏ p ∈ caseCore C, (1 + 1 / (p : ℚ))) =
      ((∏ p ∈ caseCore C, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ caseCore C, p : ℕ) : ℚ) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    push_cast
    have hp' : (0 : ℚ) < p := by exact_mod_cast hcorePos p hp
    field_simp
  have hSP : supplierProduct C =
      ((∏ q ∈ available C, (minimum q + 1) : ℕ) : ℚ) /
        ((∏ q ∈ available C, (minimum q - 1) : ℕ) : ℚ) := by
    unfold supplierProduct
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro q _hq
    unfold ratio
    rw [Nat.cast_add, Nat.cast_sub (Nat.one_le_of_lt (minimum_pos q)), Nat.cast_one]
  rw [hCP, hSP]
  unfold numerator denominator at hR
  push_cast at hR ⊢
  simp only [div_eq_mul_inv, mul_inv_rev] at hR ⊢
  convert hR using 1
  ring

set_option maxHeartbeats 5000000 in
/-- The balance forces one of the three smallest additional simple primes
in the 5502883387 branch. -/
theorem requires_first_three_with_5502883387 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hBase : coreWith5502883387 ⊆ P) :
    1762131967 ∈ P ∨ 2147483647 ∈ P ∨ 2751458011 ∈ P := by
  classical
  by_contra hn
  have hn275 : 2751458011 ∉ P := fun h => hn (Or.inr (Or.inr h))
  have noFirst : ∀ p ∈ firstThree, p ∉ P := by
    intro p hp
    simp only [firstThree, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact fun h => hn (Or.inl h)
    · exact fun h => hn (Or.inr (Or.inl h))
    · exact hn275
  let C := P.filter (fun p => p ∈ smallRemainder)
  let S := caseCore C
  let R := P \ S
  have hC : C ⊆ smallRemainder := fun _ hp => (Finset.mem_filter.mp hp).2
  have hCP : C ⊆ P := Finset.filter_subset _ _
  have hCore : S ⊆ P := Finset.union_subset hBase hCP
  have hBaseSub : coreWith5502883387 ⊆ S := Finset.subset_union_left
  have hOldCore : coreWith131071 ⊆ P :=
    (by decide : coreWith131071 ⊆ coreWith5502883387).trans hBase
  have hRP (p : ℕ) (hp : p ∈ R) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have hROut (p : ℕ) (hp : p ∈ R) : p ∉ S := (Finset.mem_sdiff.mp hp).2
  have hRlarge (p : ℕ) (hp : p ∈ R) : 60000000000 ≤ p := by
    by_contra! hsmall
    have hpP := hRP p hp
    have hd := simple_prime_cases_with_5502883387 hP E hm4 he hBase hpP
      (fun h => hROut p hp (hBaseSub h)) hsmall
    have hRemainder : p ∈ smallRemainder :=
      Finset.mem_sdiff.mpr ⟨hd, fun hpF => noFirst p hpF hpP⟩
    exact hROut p hp (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP, hRemainder⟩))
  have hprod (f : ℕ → ℕ) : ∏ p ∈ P, f p = (∏ p ∈ S, f p) * ∏ p ∈ R, f p := by
    have hsplit : S ∪ R = P := Finset.union_sdiff_of_subset hCore
    have hd : Disjoint S R := Finset.disjoint_sdiff
    rw [← hsplit, Finset.prod_union hd]
  let K := 41 ^ e * ∏ p ∈ S, p
  let K' := (1 + 41 ^ e) * ∏ p ∈ S, (p + 1)
  have E_R : (2 ^ m + 1) * K' * ∏ p ∈ R, (p + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ R, p := by
    have hE := E
    rw [hprod (fun p => p + 1), hprod (fun p : ℕ => p)] at hE
    simpa only [K, K', mul_assoc] using hE
  have hFortyOne : Nat.Prime 41 := by norm_num
  have hKold : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hFortyOne).mp (hc.dvd_of_dvd_pow hd))
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ insert 41 S := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h | h
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hKold c hc h)))
    · obtain ⟨q, hq, hcd⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
      exact Finset.mem_insert_of_mem ((Nat.prime_dvd_prime_iff_eq hc (hP q (hCore hq)).1).mp hcd ▸ hq)
  have hKpos : 0 < K := by
    apply Nat.mul_pos (by positivity)
    exact Finset.prod_pos fun p hp => (hP p (hCore hp)).1.pos
  have hβ (p : ℕ) (hp : p ∈ R) : 1 + 1 / (p : ℚ) ≤ ratio p ∧
      ratio p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    ⟨one_add_le_B (hP p (hRP p hp)).1.two_le, le_rfl⟩
  obtain ⟨L, hLR, hLF, hMain⟩ := master_gen (fun p hp => hP p (hRP p hp)) hK hKpos E_R ratio hβ
    (fun p hp c hc hd hl hneq => False.elim (hneq rfl))
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hFortyOne (by decide) E hm4
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hKold E

  have hCompat : compatible C := by
    refine ⟨Finset.card_le_one.mpr ?_, Finset.card_le_one.mpr ?_⟩
    · intro p hp r hr
      have hDvd : ∀ v ∈ source3361, 3361 ∣ v + 1 := by decide
      exact F3 3361 (hP 3361 (hBase (by decide))).1 (by decide) (by decide)
        p (hCP (Finset.mem_inter.mp hp).1) r (hCP (Finset.mem_inter.mp hr).1)
        (hDvd p (Finset.mem_inter.mp hp).2) (hDvd r (Finset.mem_inter.mp hr).2)
    · intro p hp r hr
      have hDvd : ∀ v ∈ source26407, 26407 ∣ v + 1 := by decide
      exact F3 26407 (hP 26407 (hBase (by decide))).1 (by decide) (by decide)
        p (hCP (Finset.mem_inter.mp hp).1) r (hCP (Finset.mem_inter.mp hr).1)
        (hDvd p (Finset.mem_inter.mp hp).2) (hDvd r (Finset.mem_inter.mp hr).2)
  have hAvailSub : available C ⊆ S := by
    intro q hq
    have hqb := (Finset.mem_filter.mp hq).1
    rcases Finset.mem_union.mp hqb with hb | hc
    · exact hBaseSub ((by decide : unassignedBase ⊆ coreWith5502883387) hb)
    · exact Finset.mem_union_right _ hc
  have hcn41 : (41 : ℕ) ∉ S := by
    intro h
    rcases Finset.mem_union.mp h with hBase41 | hC41
    · exact (by decide : (41 : ℕ) ∉ coreWith5502883387) hBase41
    · exact (by decide : (41 : ℕ) ∉ smallRemainder) (hC hC41)
  have hAvail (p : ℕ) (hp : p ∈ L) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41)
      (hd : q ∣ p + 1) : q ∈ available C := by
    have hqS := (Finset.mem_insert.mp (hLF p hp q hq hq2 hd)).resolve_left hq41
    have hPartition :
        ∀ q ∈ coreWith5502883387, q ∈ unassignedBase ∨ q = 5 ∨
          ∃ v ∈ coreWith5502883387, q ∣ v + 1 := by decide
    have notAssigned (v : ℕ) (hv : v ∈ S) (hvd : q ∣ v + 1) : False := by
      have heq := F3 q hq hq2 (Finset.notMem_singleton.mpr hq41) p (hRP p (hLR hp))
        v (hCore hv) hd hvd
      exact hROut p (hLR hp) (heq.symm ▸ hv)
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rcases Finset.mem_union.mp hqS with hqB | hqC
      · rcases hPartition q hqB with hU | rfl | ⟨v, hv, hvd⟩
        · exact Finset.mem_union_left _ hU
        · exact (h5no p (hRP p (hLR hp)) hd).elim
        · exact (notAssigned v (hBaseSub hv) hvd).elim
      · exact Finset.mem_union_right _ hqC
    · rintro ⟨v, hv, hvd⟩
      exact notAssigned v (Finset.mem_union_right _ hv) hvd
  let hasAvailableFactor := fun p : ℕ => ∃ q ∈ available C, q ∣ p + 1
  let U := L.filter hasAvailableFactor
  let T := L.filter (fun p => ¬ hasAvailableFactor p)
  have hPure : ∏ p ∈ T, ratio p ≤ 1 + 31 / (10 : ℚ) ^ 13 := by
    have hForm : ∀ p ∈ T, ∃ k j, 1 ≤ k ∧ p + 1 = 2 ^ k * 41 ^ j := by
      intro p hpT
      obtain ⟨hpL, hpNo⟩ := Finset.mem_filter.mp hpT
      obtain ⟨k, j, heq⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 41)
        (Nat.succ_ne_zero p) (by
          intro q hq hq2 hd
          by_contra! hn
          exact hpNo ⟨q, hAvail p hpL q hq hq2 hn hd, hd⟩)
      refine ⟨k, j, ?_, heq⟩
      by_contra! hk
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at heq
      have hodd := (hP p (hRP p (hLR hpL))).1.eq_two_or_odd.resolve_left
        (hP p (hRP p (hLR hpL))).2
      have h41odd : (41 ^ j : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    refine large_pure_leaf_product_bound
      (fun p hp => (hP p (hRP p (hLR (Finset.mem_filter.mp hp).1))).1) ?_ hForm
    intro p hp
    obtain ⟨i, j, hi, heq⟩ := hForm p hp
    have hpE : p = 2 ^ i * 41 ^ j - 1 := by omega
    exact hpE.symm ▸ pure_prime_large hi (hpE ▸ (hP p (hRP p (hLR (Finset.mem_filter.mp hp).1))).1)
      ((by decide : 14825182783 ≤ 60000000000).trans
        (hpE ▸ hRlarge p (hLR (Finset.mem_filter.mp hp).1)))
  have hMixed : ∏ p ∈ U, ratio p ≤ supplierProduct C := by
    have hd (p : ℕ) (hp : p ∈ U) : ∃ q ∈ available C, q ∣ p + 1 :=
      (Finset.mem_filter.mp hp).2
    choose! f hf using hd
    have hFL (p : ℕ) (hp : p ∈ U) : p ∈ R := hLR (Finset.mem_filter.mp hp).1

    have hmin (p : ℕ) (hp : p ∈ U) : minimum (f p) ≤ p := by
      unfold minimum
      split
      · rename_i hq
        rcases supplier_gap_16777183_with_1048447 hP E hm4 hOldCore
          (hBase (by decide)) (hRP p (hFL p hp)) (hq ▸ (hf p hp).2) with h | ⟨h, _⟩ | h
        · exact (hn275 (h ▸ hRP p (hFL p hp))).elim
        · exact h.ge
        · exact (by decide : 451104896503 ≤ 3609912911743).trans h
      · apply max_le (hRlarge p (hFL p hp))
        have hqS := hAvailSub (hf p hp).1
        have hqPrime := (hP _ (hCore hqS)).1
        have hq2 := (hP _ (hCore hqS)).2
        have hqOdd := hqPrime.eq_two_or_odd.resolve_left hq2
        have hqNd : ¬ 2 ∣ f p := by omega
        obtain ⟨t, ht, heq⟩ := even_supplier_multiplier (hP p (hRP p (hFL p hp))).1
          (hP p (hRP p (hFL p hp))).2
          hqNd (hf p hp).2
        have hT := Nat.mul_le_mul_left (2 * f p) (show 1 ≤ t by omega)
        rw [mul_one, ← heq] at hT
        omega
    have hInj : Set.InjOn f U := by
      intro p hp q hq heq
      have hpU : p ∈ U := hp
      have hqU : q ∈ U := hq
      let qFactor := f p
      have hcMem : qFactor ∈ available C := (hf p hpU).1
      have hcPrime := (hP qFactor (hCore (hAvailSub hcMem))).1
      have hc2 := (hP qFactor (hCore (hAvailSub hcMem))).2
      have hc41 : qFactor ∉ ({41} : Finset ℕ) := by
        intro hh
        exact hcn41 (Finset.mem_singleton.mp hh ▸ hAvailSub hcMem)
      have hqD : qFactor ∣ q + 1 := by
        dsimp [qFactor]
        rw [heq]
        exact (hf q hqU).2
      exact F3 qFactor hcPrime hc2 hc41 p (hRP p (hFL p hpU)) q (hRP q (hFL q hqU))
        (hf p hpU).2 hqD
    calc
      ∏ p ∈ U, ratio p ≤ ∏ p ∈ U, ratio (minimum (f p)) :=
        Finset.prod_le_prod
          (fun p hp => B_nonneg (hP p (hRP p (hFL p hp))).1.one_lt.le)
          (fun p hp => ratio_le_of_le (minimum_pos (f p)) (hmin p hp))
      _ = ∏ q ∈ U.image f, ratio (minimum q) := (Finset.prod_image (f := fun q => ratio (minimum q)) hInj).symm
      _ ≤ supplierProduct C := Finset.prod_le_prod_of_subset_of_one_le
        (by intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            exact (hf p hp).1)
        (fun q _ => zero_le_one.trans (ratio_one_le (minimum_pos q)))
        (fun q _ _ => ratio_one_le (minimum_pos q))
  have hT0 : 0 ≤ ∏ p ∈ T, ratio p := Finset.prod_nonneg fun p hp =>
    B_nonneg (hP p (hRP p (hLR (Finset.mem_filter.mp hp).1))).1.one_lt.le
  have hSup0 : 0 ≤ supplierProduct C :=
    Finset.prod_nonneg fun q _ => zero_le_one.trans (ratio_one_le (minimum_pos q))
  have hProduct : ∏ p ∈ L, ratio p ≤ supplierProduct C * (1 + 31 / (10 : ℚ) ^ 13) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L hasAvailableFactor]
    exact mul_le_mul hMixed hPure hT0 hSup0
  have hRatio :
      ((K' : ℚ) / K) = (((1 + 41 ^ e : ℕ) : ℚ) / ((41 ^ e : ℕ) : ℚ)) *
        ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
    simp only [K, K', Nat.cast_mul, Nat.cast_prod]
    rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have hpn : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p (hCore hp)).1.ne_zero
    push_cast
    field_simp
  have hm61 := exponent_ge_61_with_131071 hP E hOldCore
  have hmpow : (2 : ℚ) ^ 61 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm61
  have hmBound : 1 + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / (2 : ℚ) ^ 61 :=
    add_le_add (le_refl (1 : ℚ)) (one_div_le_one_div_of_le (by positivity) hmpow)
  have heBound := kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he
  have hCore0 : 0 ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) := Finset.prod_nonneg fun p _ => by positivity
  have hCoefficients := mul_le_mul_of_nonneg_right
    (mul_le_mul hmBound heBound (by positivity) (by positivity)) hCore0
  have hProd0 : 0 ≤ ∏ p ∈ L, ratio p := Finset.prod_nonneg fun p hp =>
    B_nonneg (hP p (hRP p (hLR hp))).1.one_lt.le
  have hFinish := mul_le_mul hCoefficients hProduct hProd0 (mul_nonneg (by positivity) hCore0)
  rw [hRatio, ← mul_assoc] at hMain
  exact (not_le_of_gt (numeric_cap hC hCompat (fun p hp => (hP p (hCore hp)).1.pos))) (hMain.trans hFinish)

private theorem pair_cap :
    ∀ r ∈ firstThree, ∀ s ∈ firstThree, r ≠ s →
      (2 : ℚ) ≤ (1 + 1 / (s : ℚ)) * ∏ q ∈ insert r coreWith5502883387, (1 + 1 / (q : ℚ)) := by
  intro r hr s hs hne
  simp only [firstThree, Finset.mem_insert, Finset.mem_singleton] at hr hs
  rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> try contradiction
  all_goals norm_num [coreWith5502883387, coreWith33554167, coreWith131071,
    Finset.prod_insert, Finset.prod_singleton]

/-- Only one of the three smallest candidates can occur in the branch. -/
theorem unique_first_three_with_5502883387 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hBase : coreWith5502883387 ⊆ P) :
    ∃! p : ℕ, p ∈ P ∧ (p = 1762131967 ∨ p = 2147483647 ∨ p = 2751458011) := by
  have unique_of_mem (r : ℕ) (hr : r ∈ P) (hrF : r ∈ firstThree)
      (s : ℕ) (hs : s ∈ P) (hsF : s ∈ firstThree) : s = r := by
    by_contra hne
    have hOut : ∀ q ∈ firstThree, q ∉ coreWith5502883387 := by decide
    have hsOut : s ∉ insert r coreWith5502883387 := fun h =>
      (Finset.mem_insert.mp h).elim hne (hOut s hsF)
    have hlt := OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E
      (Finset.insert_subset hr hBase) (pair_cap r hrF s hsF (fun h => hne h.symm)) s hs hsOut
    exact Nat.lt_irrefl s hlt
  rcases requires_first_three_with_5502883387 hP E hm4 he hBase with h | h | h
  · refine ⟨1762131967, ⟨h, Or.inl rfl⟩, ?_⟩
    intro s hs
    exact unique_of_mem _ h (by decide) _ hs.1 (by simpa [firstThree] using hs.2)
  · refine ⟨2147483647, ⟨h, Or.inr (Or.inl rfl)⟩, ?_⟩
    intro s hs
    exact unique_of_mem _ h (by decide) _ hs.1 (by simpa [firstThree] using hs.2)
  · refine ⟨2751458011, ⟨h, Or.inr (Or.inr rfl)⟩, ?_⟩
    intro s hs
    exact unique_of_mem _ h (by decide) _ hs.1 (by simpa [firstThree] using hs.2)

end OMA.Erdos1052Z41With26407
