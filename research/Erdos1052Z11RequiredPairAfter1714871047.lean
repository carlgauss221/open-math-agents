import Erdos1052Z11SeventhAfter1289301463
import Erdos1052Z11WeightedLeavesLayerOne37
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11RequiredPairAfter1714871047

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11AssignedSourcesAt119002003
open OMA.Erdos1052Z11DeepAssignedSourcesAt87093247
open OMA.Erdos1052Z11DeepAssignedSourcesAt77948683
open OMA.Erdos1052Z11WideAssignedSources10307263 (assigned_source1319329663_ge)
open OMA.Erdos1052Z11SourcesAfter10307263 (targets source_values unique_source_cases_of_balance)
open OMA.Erdos1052Z11SourceChainsAt252706303
open OMA.Erdos1052Z11WideAssignedSource493567 (assigned_source493567_cases)
open OMA.Erdos1052Z11WeightedLeavesLayerOne37 (weighted tailBound leaf_product)
open private weightedExtras from Erdos1052Z11RequiredPairAfter119002003
open private source252_ge from Erdos1052Z11Exclude252706303Minimum
open private source253_ge from Erdos1052Z11Required348372991At253755391
open private remainingSources fixedSupplier chain
  from Erdos1052Z11NextUpperAfter10307263
open OMA.Erdos1052Z11RequiredExponents (valuation_lower_bounds_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private W B weight_one from Erdos1052Z11Without240283
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

open private extraWeightTwo refinedExtras specialCore omissions
  from Erdos1052Z11RequiredPairAfter907039141

open OMA.Erdos1052Z11NextUpperAfter1289301463 (coreWith1289)
open private combinedSourceWeight from Erdos1052Z11NextUpperAfter1289301463

def coreWith1714 : Finset ℕ := insert 1714871047 coreWith1289

private def sourceWeight2147 (missing2147 : Bool) : ℕ → ℚ
  | 1048573 => if missing2147 then B 68719280127 else extraWeightTwo 2147477503
  | c => combinedSourceWeight c

private def weight (missing2147 : Bool) (p : ℕ) : ℚ :=
  if p ∈ refinedExtras then extraWeightTwo p
  else if p ∈ coreWith103 then
    ((chain p).map W).prod *
      if (chain p).getLastD 0 ∈ remainingSources then sourceWeight2147 missing2147 ((chain p).getLastD 0) else 1
  else B p

private def CheckedWeights (missing2147 : Bool) : Prop :=
  (∀ p ∈ coreWith103 ∪ refinedExtras, W p ≤ weight missing2147 p ∧ weight missing2147 p ≤ B p) ∧
  (∀ c ∈ coreWith103, c ∉ specialCore →
    c = 5 ∨ c = 61 ∨
    (fixedSupplier c ∈ coreWith103 ∧ c ∣ fixedSupplier c + 1 ∧
      W c * weight missing2147 (fixedSupplier c) ≤ weight missing2147 c))

private theorem checked_weights (missing2147 : Bool) : CheckedWeights missing2147 := by
  unfold CheckedWeights
  cases missing2147 <;> decide +kernel

private theorem weight_bounds (missing2147 : Bool) {p : ℕ} (hp : 2 ≤ p) :
    W p ≤ weight missing2147 p ∧ weight missing2147 p ≤ B p := by
  by_cases ht : p ∈ refinedExtras
  · exact (checked_weights missing2147).1 p (Finset.mem_union_right _ ht)
  · by_cases hcore : p ∈ coreWith103
    · exact (checked_weights missing2147).1 p (Finset.mem_union_left _ hcore)
    · rw [weight, if_neg ht, if_neg hcore]
      exact ⟨one_add_le_B hp, le_rfl⟩

private theorem far {missing2147 : Bool} {p c N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ weight missing2147 c) : W c * weight missing2147 p ≤ weight missing2147 c :=
  (mul_le_mul_of_nonneg_left ((weight_bounds missing2147 (hN.trans hp)).2.trans (B_anti hN hp))
    (zero_le_one.trans (weight_one c))).trans hcap

private def leafOmissions (omitMersenne : Bool) : Finset ℕ :=
  if omitMersenne then insert 2147483647 omissions else omissions

private def leafWeight (missing2147 omitMersenne : Bool) (p : ℕ) : ℚ :=
  if p ∈ leafOmissions omitMersenne then 1 else weight missing2147 p

private theorem leafWeight_one (missing2147 omitMersenne : Bool) {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ leafWeight missing2147 omitMersenne p := by
  unfold leafWeight
  split_ifs
  · exact le_rfl
  · exact (weight_one p).trans (weight_bounds missing2147 hp).1

private def leafCapForWeights (D : Finset ℕ) (β : ℕ → ℚ) (tail : ℚ) : ℚ :=
  ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287 * β 2147483647) *
    OMA.Erdos1052Z11MersenneTail61.tailBound) * ((∏ p ∈ D, β p) * tail)

private def leafCapFor (β : ℕ → ℚ) (tail : ℚ) : ℚ :=
  leafCapForWeights weighted β tail

private def leafCap (missing2147 omitMersenne : Bool) (tail : ℚ) : ℚ :=
  leafCapFor (leafWeight missing2147 omitMersenne) tail

private theorem abundance_bound_from_steps_with_weights {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm : 99 ≤ m) (he : 19 ≤ e)
    (w β : ℕ → ℚ)
    (hBound : ∀ q ∈ P, W q ≤ w q ∧ w q ≤ B q)
    (hStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      w c ≠ B c → W c * w p ≤ w c)
    (hAgree : ∀ p ∈ P, β p = w p)
    (hOne : ∀ p : ℕ, 2 ≤ p → 1 ≤ β p)
    (D : Finset ℕ) (hD : ∀ p ∈ D, 2 ≤ p)
    (tail : ℚ) (hTailPos : 0 ≤ tail)
    (hTail : ∀ (β : ℕ → ℚ) {Z : Finset ℕ}, (∀ q ∈ Z, q.Prime ∧ q ≠ 2) →
      (∀ q ∈ Z, 11 ∣ q + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 11) →
      (∀ q ∈ Z, 1 ≤ β q ∧ β q ≤ B q) →
      (∀ q : ℕ, 2 ≤ q → 1 ≤ β q) →
      ∏ q ∈ Z, β q ≤ (∏ q ∈ D, β q) * tail) :
    2 ≤ (1 + 1 / (2 : ℚ) ^ 99) * (1 + 1 / (11 : ℚ) ^ 19) * leafCapForWeights D β tail := by
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨L, hLP, hLeaf, hmain⟩ :=
    master_gen hP hK (by positivity : 0 < 11 ^ e) E w hBound hStep
  have hLeafEq (p : ℕ) (hp : p ∈ L) : β p = w p := hAgree p (hLP hp)
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hβBounds (p : ℕ) (hp : p ∈ L) : 1 ≤ β p ∧ β p ≤ B p :=
    ⟨hOne p (hLp p hp).1.two_le, by
      rw [hLeafEq p hp]
      exact (hBound p (hLP hp)).2⟩
  have hM := OMA.Erdos1052Z11MersenneTail61.leaf_product (β) (L := M)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have eq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (eq ▸ hqd)))
    (fun p hp => hβBounds p (Finset.mem_filter.mp hp).1)
    hOne
  have hZ := hTail (β) (Z := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hβBounds p (Finset.mem_filter.mp hp).1)
    hOne
  have hsplit : ∏ p ∈ L, β p =
      (∏ p ∈ M, β p) * ∏ p ∈ Z, β p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) (β)
  have hconvert : ∏ p ∈ L, w p = ∏ p ∈ L, β p :=
    Finset.prod_congr rfl (fun p hp => (hLeafEq p hp).symm)
  have hZPos : 0 ≤ (∏ p ∈ D, β p) * tail :=
    mul_nonneg (Finset.prod_nonneg fun p hp =>
      zero_le_one.trans (hOne p (hD p hp))) hTailPos
  have htot : ∏ p ∈ L, w p ≤ leafCapForWeights D β tail := by
    rw [hconvert, hsplit]
    have hNonnegM : 0 ≤ ∏ p ∈ M, β p :=
      Finset.prod_nonneg fun p hp => zero_le_one.trans (hβBounds p (Finset.mem_filter.mp hp).1).1
    exact (mul_le_mul_of_nonneg_left hZ hNonnegM).trans (mul_le_mul_of_nonneg_right hM hZPos)
  have hratio : ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ) = 1 + 1 / (11 : ℚ) ^ e := by
    push_cast
    rw [add_div, div_self (by positivity : (11 : ℚ) ^ e ≠ 0)]
    exact add_comm _ _
  rw [hratio] at hmain
  have htwo : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 99 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have heleven : (1 : ℚ) / 11 ^ e ≤ 1 / 11 ^ 19 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have hseeds : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ 99) * (1 + 1 / (11 : ℚ) ^ 19) :=
    mul_le_mul (add_le_add_right htwo 1) (add_le_add_right heleven 1) (by positivity) (by positivity)
  have hcap := mul_le_mul hseeds htot
    (Finset.prod_nonneg fun p hp => zero_le_one.trans ((weight_one p).trans (hBound p (hLP hp)).1))
    (by positivity)
  exact hmain.trans hcap

private theorem abundance_bound_from_steps {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm : 99 ≤ m) (he : 19 ≤ e)
    (w β : ℕ → ℚ)
    (hBound : ∀ q ∈ P, W q ≤ w q ∧ w q ≤ B q)
    (hStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      w c ≠ B c → W c * w p ≤ w c)
    (hAgree : ∀ p ∈ P, β p = w p)
    (hOne : ∀ p : ℕ, 2 ≤ p → 1 ≤ β p)
    (tail : ℚ) (hTailPos : 0 ≤ tail)
    (hTail : ∀ (β : ℕ → ℚ) {Z : Finset ℕ}, (∀ q ∈ Z, q.Prime ∧ q ≠ 2) →
      (∀ q ∈ Z, 11 ∣ q + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 11) →
      (∀ q ∈ Z, 1 ≤ β q ∧ β q ≤ B q) →
      (∀ q : ℕ, 2 ≤ q → 1 ≤ β q) →
      ∏ q ∈ Z, β q ≤ (∏ q ∈ weighted, β q) * tail) :
    2 ≤ (1 + 1 / (2 : ℚ) ^ 99) * (1 + 1 / (11 : ℚ) ^ 19) * leafCapFor β tail :=
  abundance_bound_from_steps_with_weights hP E hm he w β hBound hStep hAgree hOne
    weighted (by decide) tail hTailPos hTail

/-- Reuse the assigned-source weights with any certified tail on these same weighted leaves. -/
private theorem abundance_bound {m e : ℕ} {P : Finset ℕ} (missing2147 omitMersenne : Bool)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (h907 : 907039141 ∈ P)
    (hFar : ∀ p ∈ P, p ∉ coreWith1714 → 1714871048 ≤ p)
    (hMissingA : missing2147 = true → 2147477503 ∉ P)
    (hMissingM : omitMersenne = true → 2147483647 ∉ P)
    (tail : ℚ) (hTailPos : 0 ≤ tail)
    (hTail : ∀ (β : ℕ → ℚ) {Z : Finset ℕ}, (∀ q ∈ Z, q.Prime ∧ q ≠ 2) →
      (∀ q ∈ Z, 11 ∣ q + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 11) →
      (∀ q ∈ Z, 1 ≤ β q ∧ β q ≤ B q) →
      (∀ q : ℕ, 2 ≤ q → 1 ≤ β q) →
      ∏ q ∈ Z, β q ≤ (∏ q ∈ weighted, β q) * tail) :
    2 ≤ (1 + 1 / (2 : ℚ) ^ 99) * (1 + 1 / (11 : ℚ) ^ 19) *
      leafCap missing2147 omitMersenne tail := by
  have hFixed : ∀ p ∈ coreWith1714, p ∉ coreWith103 → 77948683 ≤ p := by decide
  have hLeast (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith103) : 77948683 ≤ p := by
    by_cases hcore : p ∈ coreWith1714
    · exact hFixed p hcore hout
    · exact (by decide : 77948683 ≤ 1714871048).trans (hFar p hp hcore)
  have hNo252 : 252706303 ∉ P := fun hp =>
    (by decide : ¬ 1714871048 ≤ 252706303) (hFar 252706303 hp (by decide))
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, F4, _, _, _, F8⟩ := facts hP hK E
  have h5d : 5 ∣ 2 ^ m + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h61d := sixty_one_dvd_eleven_pow_add_one he4
  have h11 : 11 ∉ P := by
    intro hp
    have h3 := (setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4).2.2.2
    exact (by decide : (11 : ℕ) ≠ 5) (h3 11 hp (by decide))
  have hsubset := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q + 1) hC
  have hTwo : 2 ^ 99 ∣ ∏ q ∈ coreWith103, (q + 1) := by decide +kernel
  have hEleven : 11 ^ 19 ∣ ∏ q ∈ coreWith103, (q + 1) := by decide +kernel
  obtain ⟨hm, he⟩ := valuation_lower_bounds_of_balance hP E h11
    (hTwo.trans hsubset) (hEleven.trans hsubset)
  have hBound (p : ℕ) (hp : p ∈ P) : W p ≤ weight missing2147 p ∧ weight missing2147 p ≤ B p :=
    weight_bounds missing2147 (hP p hp).1.two_le
  have hStep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight missing2147 c ≠ B c → W c * weight missing2147 p ≤ weight missing2147 c := by
    intro p hp c hc hd hmin hne
    by_cases hc1714871047 : c = 1714871047
    · subst c
      rcases OMA.Erdos1052Z11WideAssignedSourcesAt907039141.assigned_source1714871047_cases
          (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · cases missing2147 <;> decide +kernel
      · exact far (by decide) hlo (by cases missing2147 <;> decide +kernel)
    by_cases hc3429742093 : c = 3429742093
    · subst c
      exact far (by decide)
        (OMA.Erdos1052Z11WideAssignedSourcesAt907039141.assigned_source3429742093_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases missing2147 <;> decide +kernel)
    by_cases hc77948683 : c = 77948683
    · subst c
      obtain ⟨r, ⟨hr, hdr, hcase⟩, _⟩ :=
        unique_source_cases_of_balance hP E hm4 he4 hC h779 (by decide : 77948683 ∈ targets)
      obtain ⟨hSmall, hLarge, _, _, _, _⟩ := source_values
      rw [hSmall, hLarge] at hcase
      have heq := F3 77948683 (hP 77948683 h779).1 (by decide) (by decide) p hp r hr hd hdr
      rw [heq]
      rcases hcase with hsmall | hlo
      · simp only [Finset.mem_singleton] at hsmall
        rw [hsmall]
        cases missing2147 <;> decide +kernel
      · exact far (by decide) hlo (by cases missing2147 <;> decide +kernel)
    by_cases hc2618044087 : c = 2618044087
    · subst c
      exact far (by decide) (assigned_source2618044087_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases missing2147 <;> decide +kernel)
    by_cases hc3429742051 : c = 3429742051
    · subst c
      exact far (by decide) (assigned_source3429742051_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases missing2147 <;> decide +kernel)
    by_cases hc87093247 : c = 87093247
    · subst c
      obtain ⟨r, ⟨hr, hdr, hcase⟩, _⟩ :=
        unique_source_cases_of_balance hP E hm4 he4 hC h870 (by decide : 87093247 ∈ targets)
      obtain ⟨_, _, hSmall, hLarge, _, _⟩ := source_values
      rw [hSmall, hLarge] at hcase
      have heq := F3 87093247 (hP 87093247 h870).1 (by decide) (by decide) p hp r hr hd hdr
      rw [heq]
      rcases hcase with hsmall | hlo
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hsmall
        rcases hsmall with rfl | rfl
        · cases missing2147 <;> decide +kernel
        · exact far (by decide) (le_rfl : 21076565773 ≤ 21076565773) (by cases missing2147 <;> decide +kernel)
      · exact far (by decide) hlo (by cases missing2147 <;> decide +kernel)
    by_cases hc3832102867 : c = 3832102867
    · subst c
      exact far (by decide) (assigned_source3832102867_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases missing2147 <;> decide +kernel)
    by_cases hc1319329663 : c = 1319329663
    · subst c
      exact far (by decide) (assigned_source1319329663_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases missing2147 <;> decide +kernel)
    by_cases hc907039141 : c = 907039141
    · subst c
      exact far (by decide) (assigned_source907039141_ge (hP p hp).1 (hP p hp).2 hd hmin) (by cases missing2147 <;> decide +kernel)
    by_cases hc1289301463 : c = 1289301463
    · subst c
      exact far (by decide) (assigned_source1289301463_ge (hP p hp).1 (hP p hp).2 hd hmin) (by cases missing2147 <;> decide +kernel)
    by_cases hc959512447 : c = 959512447
    · subst c
      exact far (by decide) (assigned_source959512447_ge (hP p hp).1 (hP p hp).2 hd hmin) (by cases missing2147 <;> decide +kernel)
    by_cases hc453519571 : c = 453519571
    · subst c
      have eq := F3 453519571 (hP 453519571 hc).1 (by decide) (by decide) p hp
        907039141 h907 hd (by decide)
      rw [eq]
      cases missing2147 <;> decide +kernel
    by_cases hc1933 : c = 1933
    · subst c
      have eq := F3 1933 (hP 1933 hc).1 (by decide) (by decide) p hp 87093247 h870 hd
        (by decide)
      rw [eq]
      cases missing2147 <;> decide +kernel
    by_cases hc10307263 : c = 10307263
    · subst c
      have eq := F3 10307263 (hP 10307263 hc).1 (by decide) (by decide) p hp
        453519571 h453 hd (by decide)
      rw [eq]
      cases missing2147 <;> decide +kernel
    by_cases hc1331923 : c = 1331923
    · subst c
      rcases OMA.Erdos1052Z11WideAssignedSource1331923.assigned_source1331923_cases
          (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · cases missing2147 <;> decide +kernel
      · exact far (by decide) hlo (by cases missing2147 <;> decide +kernel)
    by_cases hc7496191 : c = 7496191
    · subst c
      rcases OMA.Erdos1052Z11WideAssignedSourcesAt907039141.assigned_source7496191_cases
          (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · cases missing2147 <;> decide +kernel
      · exact far (by decide) hlo (by cases missing2147 <;> decide +kernel)
    by_cases hc2704591 : c = 2704591
    · subst c
      rcases assigned_source2704591_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | rfl | rfl | hlo
      · exact ((by decide : ¬ 1714871048 ≤ 5409181) (hFar 5409181 hp (by decide))).elim
      · exact ((by decide : ¬ 1714871048 ≤ 119002003)
          (hFar 119002003 hp (by decide))).elim
      · cases missing2147 <;> decide +kernel
      · exact far (by decide) hlo (by cases missing2147 <;> decide +kernel)
    by_cases hc252706303 : c = 252706303
    · subst c
      exact far (by decide) (source252_ge hP E hm4 he4 hC hc hp hd)
        (by cases missing2147 <;> decide +kernel)
    by_cases hc253755391 : c = 253755391
    · subst c
      exact far (by decide) (source253_ge hP E hm4 he4 hC hc hp hd)
        (by cases missing2147 <;> decide +kernel)
    by_cases hc428717761 : c = 428717761
    · subst c
      exact far (by decide) (assigned_source428717761_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases missing2147 <;> decide +kernel)
    by_cases hc738197503 : c = 738197503
    · subst c
      exact far (by decide) (assigned_source738197503_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases missing2147 <;> decide +kernel)
    by_cases hc2147477503 : c = 2147477503
    · subst c
      exact far (by decide)
        (OMA.Erdos1052Z11WideAssignedSourcesAt907039141.assigned_source2147477503_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases missing2147 <;> decide +kernel)
    by_cases hc2147483647 : c = 2147483647
    · subst c
      exact far (by decide) (assigned_source2147483647_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases missing2147 <;> decide +kernel)
    by_cases hc228223 : c = 228223
    · subst c
      rcases assigned_source228223_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · exact ((by decide : ¬ 77948683 ≤ 29212543) (hLeast 29212543 hp (by decide))).elim
      · exact far (by decide) hlo (by cases missing2147 <;> decide +kernel)
    by_cases hc1048573 : c = 1048573
    · subst c
      cases missing2147
      · rcases assigned_source1048573_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | rfl | hlo
        · exact ((by decide : ¬ 77948683 ≤ 46137211) (hLeast 46137211 hp (by decide))).elim
        · decide +kernel
        · exact far (by decide) hlo (by decide +kernel)
      · rcases assigned_source1048573_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | rfl | hlo
        · exact ((by decide : ¬ 77948683 ≤ 46137211) (hLeast 46137211 hp (by decide))).elim
        · exact (hMissingA rfl hp).elim
        · exact far (by decide) hlo (by decide +kernel)
    by_cases hc493567 : c = 493567
    · subst c
      rcases assigned_source493567_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · exact (hNo252 hp).elim
      · exact far (by decide) hlo (by cases missing2147 <;> decide +kernel)
    have hExtra : c ∉ refinedExtras := by
      simp [refinedExtras, weightedExtras, hc1714871047, hc3429742093, hc77948683, hc2618044087, hc3429742051, hc87093247, hc3832102867, hc1319329663,
        hc2147477503, hc2147483647, hc453519571, hc907039141, hc1289301463,
        hc959512447, hc252706303, hc253755391, hc428717761, hc738197503]
    have hcCore : c ∈ coreWith103 := by
      by_contra hout
      exact hne (by simp only [weight, if_neg hExtra, if_neg hout])
    have hc11 : c ∉ ({11} : Finset ℕ) := by
      intro hh
      exact h11 (Finset.mem_singleton.mp hh ▸ hc)
    have hSpecial : c ∉ specialCore := by
      simp [specialCore, hc1933, hc2704591, hc10307263, hc1331923, hc7496191, hc493567, hc228223, hc1048573]
    rcases (checked_weights missing2147).2 c hcCore hSpecial with
      rfl | rfl | ⟨hs, hsd, hcap⟩
    · exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    · exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    · have eq := F3 c (hP c hc).1 (hP c hc).2 hc11 p hp (fixedSupplier c) (hC hs) hd hsd
      exact eq.symm ▸ hcap
  have hOmit : ∀ p ∈ omissions, p < 1714871048 ∧ p ∉ coreWith1714 := by decide
  have hNotSmall (p : ℕ) (hp : p ∈ P) : p ∉ leafOmissions omitMersenne := by
    have hnone : p ∉ omissions := by
      intro hh
      obtain ⟨hlt, hout⟩ := hOmit p hh
      exact (not_le_of_gt hlt) (hFar p hp hout)
    cases omitMersenne
    · exact hnone
    · intro hh
      rcases Finset.mem_insert.mp hh with rfl | hh
      · exact hMissingM rfl hp
      · exact hnone hh
  exact abundance_bound_from_steps hP E hm he (weight missing2147)
    (leafWeight missing2147 omitMersenne) hBound hStep
    (fun p hp => by simp only [leafWeight, if_neg (hNotSmall p hp)])
    (fun p hp => leafWeight_one missing2147 omitMersenne hp) tail hTailPos hTail

/-- With the seventh prime fixed, both 2147477503 and 2147483647 must occur. -/
theorem required_pair_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (h907 : 907039141 ∈ P)
    (hFar : ∀ p ∈ P, p ∉ coreWith1714 → 1714871048 ≤ p) :
    2147477503 ∈ P ∧ 2147483647 ∈ P := by
  constructor
  · by_contra hMissing
    have hLow := abundance_bound true false hP E hm4 he4 hC h779 h870 h453 h907 hFar
      (fun _ => hMissing) (by simp) tailBound (by decide +kernel) (@leaf_product)
    exact (not_lt_of_ge hLow) (by decide +kernel)
  · by_contra hMissing
    have hLow := abundance_bound false true hP E hm4 he4 hC h779 h870 h453 h907 hFar
      (by simp) (fun _ => hMissing) tailBound (by decide +kernel) (@leaf_product)
    exact (not_lt_of_ge hLow) (by decide +kernel)

end OMA.Erdos1052Z11RequiredPairAfter1714871047
